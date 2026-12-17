"""Reconstruct the numerical comparison from stored spectra, in SI units."""
from fractions import Fraction
import numpy as np
from paths import OUT, read, sha
from field import real_sector, interpolated, flux_rms, CORE, SHELL


def close(a, b):
    # Replay tolerance in floating arithmetic. No physical error model is implied.
    np.testing.assert_allclose(a, b, rtol=3e-11, atol=3e-14)


def bands(rho, energy):
    return 1000 * np.array([flux_rms(np.sqrt(energy), rho, interval)
                            for interval in (CORE, SHELL)])


def vmec(case, arm, show=False):
    folder = OUT / case / arm
    record = read(folder / "summary.json")
    report = read(OUT / case / "acceptance.json")
    opposite = case in ("core301", "shell301")
    expected = report if opposite else report[arm]
    current = None if opposite else read(folder / "resonance.json")
    path = folder / "field.npz"
    if current is not None:
        assert current["spectrum_sha256"] == sha(path)
    r = np.array(record["rhos"])
    with np.load(path, allow_pickle=False) as data:
        m, n = data["xm"], data["xn"]
        assert len(set(zip(m, n))) == len(n) and np.all(n % 3 == 0)
        assert np.all(m >= 0) and np.all(n[m == 0] >= 0)
        B = interpolated(data["s"], m, data["b"], r)
    sector = real_sector(m, n, B, ms=record["ms"])
    close(sector, record["B1_T"])
    energy = np.sum(B[:, n != 0]**2, axis=1) / 2
    core, outer = bands(r, energy)
    close([core, outer], [expected["core_mT"], expected["outer_mT"]])
    if case == "blind801" and arm == "shaped":
        retained = (abs(n) == 3) & (m <= 8)
        limited = bands(r,(B[:,retained]**2).sum(axis=1)/2)[0]
        higher = bands(r,(B[:,abs(n)>3]**2).sum(axis=1)/2)[0]
        weighted = (sector**2) @ np.where(np.asarray(record["ms"]) == 0,.5,.25)
        close(limited,bands(r,weighted)[0])
        close(higher,expected["higher_mT"])
        assert .601 <= limited < .6015 and .606 <= core < .6065
        print(f"801 shaped core (mT) n=3 through m=8 {limited:.9f}, higher n {higher:.9f}")
    if opposite:
        assert sha(folder/"input.json") == report["input_sha256"]
        print(f"{case:10} {arm:7} core {core:.9f} outer {outer:.9f} mT")
        return core, None
    # Input is the angular RMS profile, already in geometric angles.
    profile = current["aligned"]
    s, J = np.asarray(profile["s"]), np.asarray(profile["profile_Am2"])
    jmax = np.max(J[(s >= .3**2) & (s <= .95**2)])
    close(jmax, profile["maximum_Am2"])
    peak = np.argmax(np.where((s >= .3**2) & (s <= .95**2),J,-np.inf))
    close(np.sqrt(s[peak]),profile["rho"])
    if case == "blind801" and arm == "shaped":
        assert abs(profile["rho"]-.61)<.005 and abs(profile["q"]-1.)<.01
    print(f"{case:10} {arm:7} core {core:.9f} outer {outer:.9f} mT   J {jmax/1000:.6f} kA/m^2")
    if case == "blind801" and arm == "shaped":
        doc = read(OUT / "annulus/in06.json")
        scale = float(Fraction(doc["B_axis_T"]))
        indices = [record["ms"].index(k) for k in [0, 1, -1, 2, -2, 3, -3]]
        seven = sector[:, indices]
        signed = [[float(Fraction(v)) for v in row]
                  for row in doc["extra_signed"] + doc["observations"]]
        close(seven[(r >= .06) & (r <= .30)], np.asarray(signed) * scale)
        close(np.asarray(record["final"]["axis_m"]) / float(Fraction(doc["R_axis_m"])),
              [float(Fraction(x)) for x in doc["axis"]])
        proj = (seven**2) @ np.array([.5]+[.25]*6)
        assert (proj <= energy+1e-18).all()
        print("inner seven-component RMS (uT)", 1e6*np.sqrt(proj[r == .06][0]))
        if show:
            print("rho,full_mT,seven_mT,m0_uT,c1_uT,s1_uT,c2_uT,s2_uT,c3_uT,s3_uT")
            for i in np.flatnonzero(r <= .30):
                print(",".join(f"{x:.10g}" for x in
                               [r[i], 1000*np.sqrt(energy[i]), 1000*np.sqrt(proj[i]), *seven[i]*1e6]))
    return core, jmax


def desc(arm):
    folder = OUT / "feedback14"
    summary = read(folder / (arm + ".json"))
    with np.load(folder / (arm + ".npz"), allow_pickle=False) as data:
        for suffix in ("", "h"):
            m, n = data["mn"+suffix].T
            energy = data["B"+suffix]**2 @ ((n != 0)*np.where(m == 0, .5, .25))
            ref = summary["fine"] if suffix else summary
            measured = bands(data["rho"], energy)
            close(measured, 1000*np.array([ref["core_T"], ref["outer_T"]]))
            if not suffix:
                core, outer = measured
    close([core, outer], [read(folder/"decision.json")[arm][k] for k in ("core_mT", "outer_mT")])
    print(f"DESC       {arm:7} core {core:.9f} outer {outer:.9f} mT")
    return core


def run(show=False):
    for case in ("blind301", "blind801"):
        reference, J = vmec(case, "rigid")
        shaped, K = vmec(case, "shaped", show)
        print(f"{case} gain {reference/shaped:.8f}, current ratio {K/J:.8f}")
    trial, L = vmec("check801", "shaped")
    assert trial > 1.30 and reference/trial < 4 and L/J < 1
    assert not read(OUT/"check801/acceptance.json")["passed"]
    print(f"missed targets, gain {reference/trial:.8f}, current ratio {L/J:.8f}")
    for name in ("core301", "shell301"):
        vmec(name, "shaped")
    gain = desc("rigid")/desc("shaped")
    close(gain, read(OUT/"feedback14/decision.json")["gain"])
    print(f"DESC gain {gain:.8f}")
    print("PASS stored spectra and current profiles")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    run(True)

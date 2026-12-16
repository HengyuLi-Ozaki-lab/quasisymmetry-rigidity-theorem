# A4 和 W4 大型源码复算

**PAPER · 同一生成器的来源核对。** 范围取自 A197 的 [模块表](../../clean/graph.json)。原目录为 `A4` 或以 `W4` 开头，且 [冻结源码](../../clean/src/) 至少 262144 字节的模块共 10 个，合计 5569983 字节。此核对不运行 Lean，不提供独立推导或异机重建证据。

本目录可写时，在装有 SymPy 的 Python 环境执行 `python -B run.py`。本机使用 Python 3.12.2 和 SymPy 1.14.0。每项成功输出 `MATCH SHA256 模块名`，全部通过才返回 0。完整命令、版本、各步退出码及结果见 [LOG](LOG)。

[run.py](run.py) 按 [输入清单](inputs.sha256) 校验 40 个原脚本和两段头文本，将其拷入本目录下新建的临时目录，串行运行生成器。输入总计 111266 字节，不含目标源码或生成后的系数表。W4m、W4o 的头文本与 W4h 逐字节一致，临时副本共用同一份输入。复算后逐件与冻结源码比较字节，同时与模块表比较 SHA-256。

| 原目录 | 重算路径 | 核对模块 |
|---|---|---|
| A4 | 从 `spatial_pinney_twist` 三个脚本经 A3 的 `PinCompute.py` 得原整数表，`PinBez.py` 计算五组 Bézout 系数，`PinGenerate4.py` 输出源码 | PinIdentityS、PinIdentityT |
| W4a | 从 A55 的 `LeftGen55.py` 重建 `LeftData.json` 并核对其原散列，沿 A81、A129、A139、A140 递推，运行 `GenW4a.py` | FormsW4a |
| W4h | 同一 A55 输入经 A139、W4d，运行 `Emit.py` 和 `Rows.py`，再用 `Chunk.py Raw Rows` 分拆长式 | RawW4h、RowsW4h |
| W4m | 经 W4h 的 `Obstruct.py` 和本组的 `verify.py`，运行 `Gen4m.py` | RawW4m |
| W4o | 经 W4h 的 `Obstruct.py` 和本组的 `Lift.py`，运行 `Gen4o.py` | LowW4o、RawW4o、DataHW4o、DataJW4o |

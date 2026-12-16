# 大型 Lean 文件复算索引

从 `clean/graph.json` 的 5,084 项中选出所有至少 256 KiB 的 Lean 源文件，共 117 个，合计 208,366,024 字节。下表按模块列出分组、原大小和 SHA-256。每个模块名链接到此次重建的实际源文件。

用 Python 3.12.2 与 SymPy 1.14.0 执行 `python -B large_sources.py --run`。命令按组在临时工作区重算，用完整内容和散列核对目标文件。可从根目录分别运行下表的命令。完整复算的[历史输出](logs/large.txt)与当前表可用 `python3 -B large_sources.py --check` 对照。后者不执行生成器。

| 组 | 命令 | 大文件 | 起点或方法 |
|---|---|---:|---|
| g0 | `python -B generators/g0/run.py` | 7 | [四阶卷积、整数消元](generators/g0/README.md)。重建的 DataW0q.json 与 g1、g2 读取的两份文件散列相同。 |
| g1 | `python -B generators/g1/run.py` | 71 | [共享算术表](generators/g1/README.md)。保留原运算及输出编码，按最后使用位置释放中间值。 |
| g2 | `python -B generators/g2/run.py` | 27 | [系数表和分块编码](generators/g2/README.md)。保留给定的整数证书等输入，未重做发现证书的搜索。 |
| g3 | `python -B generators/g3/run.py` | 10 | [A4 和第 4 支](generators/g3/README.md)。从原计算和少量模板重建。 |
| ua | `python -B terminal/W0Ua/regenerate.py` | 2 | [末端九文件](logs/terminal-generation.txt)。两份核验文件达到大小门槛。 |

**证据界限。** 这些程序展示原始符号计算怎样变成部分 Lean 源文件。复跑原生成器不算两个不共享代码的计算。没有把符号搜索的正确性作为定理的前件。检验它们确实给出场方程的矛盾需要按 [验证说明](REBUILD.md) 执行完整 Lean 编译和内核重放。小于门槛的源码同样全部编译，生成索引不宣称逐一重演它们的产生过程。

| 组 | 模块 | 字节 | SHA-256 |
|---|---|---:|---|
| g0 | [CheckAHa](clean/src/CheckAHa.lean) | 556102 | `983c45c66228b2f0cc01329598b23ad752e1f20824d4ba877fb085b45dfd2499` |
| g0 | [CheckBHa](clean/src/CheckBHa.lean) | 1911653 | `5942a1bbbb50532435a76b76503e01ad930a17b2aea91a5dc3ada9160ea120b6` |
| g0 | [FourthW0n](clean/src/FourthW0n.lean) | 397944 | `9a8ef178012ffed97493cb41dee83ff226a7e9051c8a6102fd69e36aaa9da9f6` |
| g0 | [GcdJt](clean/src/GcdJt.lean) | 421106 | `42558840ee877c059170a86e2c24b3b4a545984c5d49a4209b26dfe488f997e1` |
| g0 | [NodesW0q](clean/src/NodesW0q.lean) | 723393 | `422084c35a2d26e77b16b4327b97df069fe2dbd034e1cb85c4b6e89ac127eda0` |
| g0 | [ProjectBHa](clean/src/ProjectBHa.lean) | 280002 | `614db015fc94ffd81117632e4bc5c116d53e4b8d124480ebd4f4bf7486f86767` |
| g0 | [TableGm](clean/src/TableGm.lean) | 397821 | `6bff62448022fdbb603973cb18236236fa7eb9a21ae997bd66cd13cea7007c72` |
| g1 | [Cells0V](clean/src/Cells0V.lean) | 3294762 | `b65fc72fd73c66a62a6c861ba6e2509218d0d9b6deb8e031c1f6a4d2d4010cf2` |
| g1 | [Cells10V](clean/src/Cells10V.lean) | 1730039 | `da2063149faad14d899cd802e27ebec0e22733c0a4851dcce37d292d8daf03d9` |
| g1 | [Cells11V](clean/src/Cells11V.lean) | 1116410 | `e87883d13a74df32c0b64b9266ee78b37780c312787fbb6470cd3ffb95949723` |
| g1 | [Cells12V](clean/src/Cells12V.lean) | 3144286 | `62631d75f553b27755be0ef11341c53ccf0980ca50ec87d8dfeb8fb51473cf25` |
| g1 | [Cells13V](clean/src/Cells13V.lean) | 2319154 | `4e5cc1f46b4126b6650c668289711faadd79f3943add3b47e11ef45e3b27cb94` |
| g1 | [Cells14V](clean/src/Cells14V.lean) | 2435775 | `0d1305eaa5480ab69e46013ff8903d10eb5c6ab282bb0fae54d8e1fa894e8da2` |
| g1 | [Cells15V](clean/src/Cells15V.lean) | 6424436 | `efb229dbb0e248ac64fa6c64b1afe104a303c610737197ae5264f17abc8ecd30` |
| g1 | [Cells16V](clean/src/Cells16V.lean) | 4651902 | `bd3ea74738aee26b95715e21159551d9b82fb67e182a8f1bd81f4b679edd5568` |
| g1 | [Cells17V](clean/src/Cells17V.lean) | 914856 | `5d03a7a910c29f367a01c61b691226257480d35d0ff579b40862ba2c80e14721` |
| g1 | [Cells18V](clean/src/Cells18V.lean) | 481318 | `4c818733c318f150aeba9a20b3c4c3c388b535b772e4cd2bdc2b6f7734421a96` |
| g1 | [Cells19V](clean/src/Cells19V.lean) | 422205 | `bac4d7a44dd7c3a7c269d593d4ccaa1874ba1eec61e975a00c65e00cff91cec9` |
| g1 | [Cells1V](clean/src/Cells1V.lean) | 3432087 | `ff6701416d4cea50de965a912f4d7f6e2b36cf86e64fe1a80613a572f1ffd31c` |
| g1 | [Cells20V](clean/src/Cells20V.lean) | 2031265 | `2289e850414dd4ca130db8c7d61d603ff4aba4232523d09cdc922c5ae91e33b3` |
| g1 | [Cells21V](clean/src/Cells21V.lean) | 5526216 | `6b173f416aeff576ee5c2daef803776e0d7a7897e85fdbd6989d7aca4867f349` |
| g1 | [Cells22V](clean/src/Cells22V.lean) | 541430 | `c1b37ef78afe3e8c80678440a47fc6888dce628ea4cb3ad035ea3146cd4d623c` |
| g1 | [Cells23V](clean/src/Cells23V.lean) | 862124 | `35d79734a62caac43fdfe1878ac44c049490ba3be941a1f5a610c2335b3d2871` |
| g1 | [Cells24V](clean/src/Cells24V.lean) | 938989 | `be22179c54f55700e14fb168d5f01d367654111a89007db1325a34056227dde8` |
| g1 | [Cells25V](clean/src/Cells25V.lean) | 1197894 | `58b812a66b8a57c7b28d0be1f5119adaf358218a07a30fe5d3b73c34b1eeb90e` |
| g1 | [Cells26V](clean/src/Cells26V.lean) | 3977551 | `d3be5ce45291b7dd629e7e678d231485a88432c6e8c8005f3b7ed3206b475f3d` |
| g1 | [Cells27V](clean/src/Cells27V.lean) | 1039098 | `b493b1494551ae5ae5c81a234535f73bbd3646482e299a0ca23ca115e3e8044e` |
| g1 | [Cells28V](clean/src/Cells28V.lean) | 998263 | `4d1f706ae1ada4e16f35c416bd6955e5041512f9b2abf1e158263c1eadaeafa0` |
| g1 | [Cells29V](clean/src/Cells29V.lean) | 2701255 | `6419dee9c7a8620a25026440b66caae1d8f09a311ab71016d41d26a1b400aa3e` |
| g1 | [Cells2V](clean/src/Cells2V.lean) | 2008207 | `24506b7f67850308ae50284ed92eb1592a1c0df6edf3cbea8561557573e61172` |
| g1 | [Cells30V](clean/src/Cells30V.lean) | 859912 | `333073ee64899de02bd6194c782f81a1b708b1e6ddf64f896e7415ccf6f5c46b` |
| g1 | [Cells31V](clean/src/Cells31V.lean) | 1314545 | `e33fd0e5d6b5b7aff146237434644d3e352c6e759e18ed86c24d7c1af91b93ea` |
| g1 | [Cells32V](clean/src/Cells32V.lean) | 1231947 | `ae1e10dab625929bc70cf5d5f0aa08bb6f15e1c99d45e4414c9a4df235fc8277` |
| g1 | [Cells33V](clean/src/Cells33V.lean) | 1181172 | `c240f3bb81f220679b6e435aa164783b6ab776015f57400ce26b8614bdcfe3a6` |
| g1 | [Cells34V](clean/src/Cells34V.lean) | 679854 | `ff8a9741835705b1218696bb2e3d91dfc27073983e5862f0b20b47d95b2be382` |
| g1 | [Cells35V](clean/src/Cells35V.lean) | 2906030 | `c8921e102e09c2ec5604bbb575ae4eab241a1ca42760bcc6fbfde3e7c0a80877` |
| g1 | [Cells36V](clean/src/Cells36V.lean) | 1036658 | `0a77f3d6ae876d0918ed22d3b6f058ed8792e206bac94d68a9f6e461f321d234` |
| g1 | [Cells37V](clean/src/Cells37V.lean) | 559806 | `451a9d5f19a36f1fe52de798cb85970e522908c870e0a5ddf7fbd7a4bc953452` |
| g1 | [Cells38V](clean/src/Cells38V.lean) | 1929279 | `d0339159c9ad216cd499506b8987b0e154bd07611534c8fd5d79f6f94d65a727` |
| g1 | [Cells39V](clean/src/Cells39V.lean) | 824072 | `227519e089e26a72accac0a901fac29e7864655d0888cf8f50f3736e7f485e34` |
| g1 | [Cells3V](clean/src/Cells3V.lean) | 3897467 | `96c2090953ce84c51ca859eb2378da8f894c35ae8f3c6d27d8cca0fb4063d0d7` |
| g1 | [Cells40V](clean/src/Cells40V.lean) | 1907797 | `c1cac31e42da5d944ac97ece73f0591323cc5a3480fc09fe72a97017793b5317` |
| g1 | [Cells41V](clean/src/Cells41V.lean) | 2562419 | `f9550a57f6ad40a489972da34b1c850a205378fc91a03d742d4a3996ebf74827` |
| g1 | [Cells42V](clean/src/Cells42V.lean) | 1409510 | `fce29dd919d7acca44605d4176ef0aa157331b922db2464a942a54bfb17315e1` |
| g1 | [Cells43V](clean/src/Cells43V.lean) | 1277710 | `64ee4e9bb764a91ca6809b746ca18105565d9a4a82568424a0c0dd431836153c` |
| g1 | [Cells44V](clean/src/Cells44V.lean) | 982750 | `81a6fd4e246789b217c108e061e6bcaab26944dab479234dc43a5af3a1341187` |
| g1 | [Cells45V](clean/src/Cells45V.lean) | 856472 | `e4d04dd926ec2b8e239063da39fae7f9a72776b9c1ffed09bf50f5a7e17b2018` |
| g1 | [Cells46V](clean/src/Cells46V.lean) | 2205466 | `aabd4a7896c0a2ae4918e77f316e0064e4c14a265069cf18720169b2293e6262` |
| g1 | [Cells47V](clean/src/Cells47V.lean) | 1762704 | `c7e577f6c23391e67cf0bd4a486d3177a3506fd8108683a5f384604ab4db7bfd` |
| g1 | [Cells48V](clean/src/Cells48V.lean) | 2132829 | `6f3657ecdd1e1b0b52f06cdb602fb0cb52f7832046f01dfbba22bfade8394fa1` |
| g1 | [Cells49V](clean/src/Cells49V.lean) | 2272395 | `3f236121474c2f938296988ddd995f827dbe7b5617bf8245306231a8bba1779f` |
| g1 | [Cells4V](clean/src/Cells4V.lean) | 2387136 | `821f0859f01a7062df748b343cf9188a568ee131659a45f023e79d2869257671` |
| g1 | [Cells50V](clean/src/Cells50V.lean) | 2374367 | `78882c07ad530883c5eb335bd220392d69827ffda055f90ff5551f506d69660d` |
| g1 | [Cells51V](clean/src/Cells51V.lean) | 2624475 | `3053884a710f34f2a34de8191f2f3371d3b013e92120386138b5673c7f864c1d` |
| g1 | [Cells52V](clean/src/Cells52V.lean) | 2674609 | `39b215e892a9121b460117a363ca9b3effe60aeb121ca0bfcf9315e05d3f2a6a` |
| g1 | [Cells53V](clean/src/Cells53V.lean) | 4025179 | `64983f97c64f1ec4b8786f501bcdd555bbd46b043689406f261b64454f59250e` |
| g1 | [Cells54V](clean/src/Cells54V.lean) | 1530486 | `bdae4e7b9db17dfbe57c6e6873fbd7356af4ac385a14cbd29014857c3d113508` |
| g1 | [Cells55V](clean/src/Cells55V.lean) | 2052891 | `a29dc0ccebed35a1981fe766bc8d5e04d065b1ea8d238d69cf0ce3210d39b321` |
| g1 | [Cells56V](clean/src/Cells56V.lean) | 2560163 | `5c262b959667244e98729ac8c4ae541b941e8e95b4e7f05206207b57ec08493e` |
| g1 | [Cells57V](clean/src/Cells57V.lean) | 1932440 | `19361ee2d4d2b489236409716717411413f05d5f97b8ded17683b58a55b95b8d` |
| g1 | [Cells58V](clean/src/Cells58V.lean) | 1547442 | `afd8b6e4d4387f222feaf0c2c056853634aca7ed1a571511a17c466dfaae1eb9` |
| g1 | [Cells59V](clean/src/Cells59V.lean) | 1709490 | `ff93a7a798e461967fe70e65b155dfb02c4c8f2ad937d653c65aa4becc37205a` |
| g1 | [Cells5V](clean/src/Cells5V.lean) | 3085084 | `050c5fc4411fb46054bb8877ec1e78c79922bfe25c14c5ed2fa49fd5c3b207fc` |
| g1 | [Cells60V](clean/src/Cells60V.lean) | 2601895 | `6b5e404069f59a9c1b3ed328e6a3d8098308951a1c19ed960771bf37737551e9` |
| g1 | [Cells61V](clean/src/Cells61V.lean) | 2782279 | `8f3db9972c2d2071b4a732157594fccdde9939510316c46c22fef24c243b3bd2` |
| g1 | [Cells62V](clean/src/Cells62V.lean) | 2841925 | `68f5468b81ccd7459756abd5f3d739aae5af2bb9c888fdefac5467c5dca19173` |
| g1 | [Cells63V](clean/src/Cells63V.lean) | 1344335 | `f00b7e4351307d75f3098ef1e22377993c17c63d0aed988454f94f01197d38ed` |
| g1 | [Cells64V](clean/src/Cells64V.lean) | 1857171 | `b226d9a1c4113914400dde0b49b98243f088778d72f2d0473c16ab760a9e2cc6` |
| g1 | [Cells65V](clean/src/Cells65V.lean) | 3043426 | `f9df4ac7ff5febea75d7c4dc4f09140215e2da8a670ac191e57673edc7bffd8d` |
| g1 | [Cells66V](clean/src/Cells66V.lean) | 1031275 | `01b5f46b481d5883b6389eaf379f64264090d9c94b7e83521df201f24e15f882` |
| g1 | [Cells67V](clean/src/Cells67V.lean) | 2307273 | `58357d34a9d9b11c86c2ddf780f6f9c5848496b761dd04496dc0525eadf808bd` |
| g1 | [Cells68V](clean/src/Cells68V.lean) | 960002 | `6c1d8f584817ff881db7b09213a96925cef585d61a551e5f769fa11846571d7c` |
| g1 | [Cells6V](clean/src/Cells6V.lean) | 1777807 | `7ed5e2d8830cc992c04d0ed0d62f97b6434ec026387082b5434f626f90954ecf` |
| g1 | [Cells7V](clean/src/Cells7V.lean) | 1508970 | `b1089aca7ce27d6638e0f1cde01834648d667f2910cdc496c188933f6cf02013` |
| g1 | [Cells8V](clean/src/Cells8V.lean) | 1188570 | `082aea497bf4372e4724dfcf493280d4c4fe45edd3df90c9564bfc5a94ed73a4` |
| g1 | [Cells9V](clean/src/Cells9V.lean) | 3221986 | `d58c78987995bba1605bc058683dc2ed98ef74ab2cba6a3604ad8de35851f6ed` |
| g1 | [Rows1U](clean/src/Rows1U.lean) | 327283 | `3df086bf4ec81266679551b9140b3da82db07a1805584d6dab054889728777f3` |
| g1 | [ValuesW](clean/src/ValuesW.lean) | 10585408 | `4e5d45aa96c51b8d913068c13e65da433eaaf7550b0f73bd6c1c7def866dc36f` |
| g2 | [Chunks2iK](clean/src/Chunks2iK.lean) | 1060210 | `04ecd1ccdb7544a77aae31d9e770aa50a3c4ca76393fddcc5bd7c24985b06a3e` |
| g2 | [Data2f](clean/src/Data2f.lean) | 1349860 | `c84d3c9743e150b707bde2a3255c30c22fccfd74e884f558fe7be412ecbdcb59` |
| g2 | [Guess2u](clean/src/Guess2u.lean) | 708684 | `0367a96e63236168107e00fca96afd3397f1b8b16220fe7285bf6d55a8499483` |
| g2 | [Guess2uI](clean/src/Guess2uI.lean) | 971920 | `7d79ceb1887f127cddb3ed7f8732cf804c15b392dff2100d6e940967f3e12c53` |
| g2 | [MixD2u](clean/src/MixD2u.lean) | 2770885 | `30b9a1a2a374fdc8f0eb3046a76689b69f8a6a3f2743351c161e49c3f6c2e31a` |
| g2 | [MixD2uI](clean/src/MixD2uI.lean) | 5498760 | `47a188ccfae968ac3d5fda9827f895308229e3313cc39cf49da9ad1085f30336` |
| g2 | [MixH2u](clean/src/MixH2u.lean) | 4086971 | `aca97ff0c6dcbf3ba77ea5fd757def67b0cb17f5989189d6c891a504f6bb517d` |
| g2 | [MixH2uI](clean/src/MixH2uI.lean) | 7685708 | `71bb3c95c5dd89566df49ed482d3f0cff158071d7f75f46230b85bdb6f6b7590` |
| g2 | [MixR2u](clean/src/MixR2u.lean) | 3720166 | `e62d8b39b7a9b11f6600600c5593642299892130b03e87aecca80d5cc51fc40d` |
| g2 | [MixR2uI](clean/src/MixR2uI.lean) | 7040645 | `b914d9819b58ae5936e70257808f250ac5f0ed7a58c118589babf61b21ea1288` |
| g2 | [Slice10U](clean/src/Slice10U.lean) | 290663 | `455e395fae04f4351b938aca30b5d11f310e278d6d8be83b63dbc3a74ca015eb` |
| g2 | [Slice10UI](clean/src/Slice10UI.lean) | 408214 | `668f80859d92e331b017745fdde7b5d576a5f6167d27676f52bd6a1f29c4df62` |
| g2 | [Slice11U](clean/src/Slice11U.lean) | 283285 | `369c9d586ee6d7f584f15be5cf1b6286402d305f082dc766177d2c068b148ace` |
| g2 | [Slice11UI](clean/src/Slice11UI.lean) | 432261 | `2a816a3be57a226e32d202b88f02c0082d3e6ff4e26063a11b92f2cfe295df6f` |
| g2 | [Slice3UI](clean/src/Slice3UI.lean) | 267727 | `6885257ae57d45b8999582d1c0218f5d7200644a65bdc437c5a9b36e7abccc3a` |
| g2 | [Slice5U](clean/src/Slice5U.lean) | 287922 | `b04ee3029319dbd7356ced59da0e81544869650d7ec48926e3340764d467269a` |
| g2 | [Slice5UI](clean/src/Slice5UI.lean) | 325392 | `092947f733069f8a3c97d3e0664926339c2618a69481a8cc0aecf2b05ae46137` |
| g2 | [Slice6U](clean/src/Slice6U.lean) | 269889 | `1016da6256c4fbbe1ffbfff3e335b08b1113190b6350878b29c718ae7585f8cb` |
| g2 | [Slice6UI](clean/src/Slice6UI.lean) | 320192 | `2bf73a12ddf4afeb91af3b8ef016d05c428f1772d22f6ec0b9aebf8ca883da8e` |
| g2 | [Slice7U](clean/src/Slice7U.lean) | 301874 | `cd26010b2b7b395f98112ff8d32c269ad0e6db70ec97e4d76fbd7c5980c78ca7` |
| g2 | [Slice7UI](clean/src/Slice7UI.lean) | 354641 | `0997222810d054347e056c00de427bd9a63c3cdc313a1a6dc9febbe5fd9d0fb3` |
| g2 | [Slice8U](clean/src/Slice8U.lean) | 308979 | `424519fb444bad3d608672c71973274cc3fc13b8e0c01b8162dc450bc7b08e8d` |
| g2 | [Slice8UI](clean/src/Slice8UI.lean) | 401650 | `60622c2324b2564a1b9ba5ccd07b669cbbd074f31f7f03c8ec4740cdc62c6870` |
| g2 | [Slice9U](clean/src/Slice9U.lean) | 270977 | `438857d024973d02a221ac856c434987be9382cfef104986fa409250c40e65a2` |
| g2 | [Slice9UI](clean/src/Slice9UI.lean) | 357361 | `19cf2a2cf23010c50e0a277fdd393466e78a8846d1f9c8264a0e9d128162bcb8` |
| g2 | [Tables2s](clean/src/Tables2s.lean) | 509018 | `811cdf65f34528099515a54db21d04bffdc449ce041be29e53d3feb9a0592a1f` |
| g2 | [Values2p](clean/src/Values2p.lean) | 4269767 | `6d38c5be9cf4e926ec1253d73b18a9a91cf342970e5442087549bb7c6f41ff79` |
| g3 | [DataHW4o](clean/src/DataHW4o.lean) | 426745 | `2bd69d7d998cc7a932f7eee15969326e78ea76d390653d5ae7bb725c1851b4ed` |
| g3 | [DataJW4o](clean/src/DataJW4o.lean) | 619170 | `a90ebc7c564bc9ba7cd2e76576eda39b66594263f34ef79fc7c9c66b15404875` |
| g3 | [FormsW4a](clean/src/FormsW4a.lean) | 283122 | `16c87888c654bfead2152bae4bd8512b7cb4f453eeae5ce4b42f5bc23be842ad` |
| g3 | [LowW4o](clean/src/LowW4o.lean) | 367031 | `819994ad3d5857254c0baf6cfbbc20564c44accf71456c48ad561f43b30e6343` |
| g3 | [PinIdentityS](clean/src/PinIdentityS.lean) | 529823 | `f58a84ff359e1eee879cf1d53d50da762b1903bd66e466990f387f50539d4d77` |
| g3 | [PinIdentityT](clean/src/PinIdentityT.lean) | 2020508 | `5d1d59e342149cba6599a72bd72ee4188c9229c1cb134684bc7d68320e58b32b` |
| g3 | [RawW4h](clean/src/RawW4h.lean) | 288928 | `02e4c0c8ee0d1cef78f324731cc30b474d5bd74b8d70d02021e8fe88b19c853f` |
| g3 | [RawW4m](clean/src/RawW4m.lean) | 280786 | `da2ee365a41e9c478d375d39c75d55858be78e949f6d16f58e80b66eff77bb36` |
| g3 | [RawW4o](clean/src/RawW4o.lean) | 271087 | `2abfdce23d7bcee43f391d9172a7d6847764300c5a83cdd22182e2c8db492370` |
| g3 | [RowsW4h](clean/src/RowsW4h.lean) | 482783 | `a20039b9b440945cc95cea940a2808bb0e94508acb9d2ddbd7861803cc4b0038` |
| ua | [Check0Ua](clean/src/Check0Ua.lean) | 464662 | `af4d510185fb3feaa5c006be2e747bb04009fde28f6c3f28f9425aee27ed9f36` |
| ua | [Check1Ua](clean/src/Check1Ua.lean) | 1226054 | `7aa6e773c39b657fa46bca653f57937af69d7fc97d384e0387d8e658cf542c38` |

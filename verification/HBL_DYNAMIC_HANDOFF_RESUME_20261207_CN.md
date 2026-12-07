# 动态选择速率 Hartree §2.13｜独立接续账本（2026-12-07）
- 正式交接 START_HERE_CN.md：历史账本11/13（独立，不能与指定速率50环境相加）；固定基线 ef8c027de2485b9c4e166c97215743c4ef0c100d。源包已解包并通过 SHA256 清单。未重新启动11个历史根。私有修订 TeX 尚未取得，不以早稿替代。
- CI 47721062853（job 146308590663）completed/Success；逐一核查三个 STRICT TARGET：log_clock_integral、clock_trap_iff、weighted_clock_integrated_gate，均仅标准三公理。固定 Lean 4.35.0-rc3，Mathlib a98628e16c11f5167f16124105ddce53efa9bfe5。新增独立公开辅助3个，不计为§2.13完整通过。
- 新增公开候选 HBL/SelectedClockIntegratedTerminal.lean，提交 0dce0d4657cfab7b6a1b160deb3a798c68022236；独立严格工作流 5522890b21bd56424f5957a133deca062763ef38，CI 47727215379。两个目标：shifted_decay_integral、integrated_clock_terminal_bound。用积分尺度预算 A+eps(t-s) 及有效阻尼 d=kappa-(gamma+theta)eps>0 推出抽象 Bochner 终端界 M ell(s)^gamma exp((gamma+theta)A)/d。尚未验收，不计入通过数。
- 保持真实四区残差、参数 Lipschitz、同一 Cramer 选定轨道、实际 Fourier/物理接合为未闭合项；抽象输入的 Bochner 可测性和范数界不能替代真实源的验证。不公开上传私有交接源。

## 2026-12-07 终端积分严格通过，截断尾误差接续
- CI 47727215379 job 146328146637 completed/success；原始日志确认 shifted_decay_integral、integrated_clock_terminal_bound 两目标均仅 Classical.choice、Quot.sound、propext。独立公开辅助3→5，原历史完整环境11/13不变。
- 新候选 HBL/SelectedClockIntegratedTail.lean commit d10509959352c039f27ea9b54b4a63782cbdb6bc，CI 47734201789（工作流 b19dd8905095fbb5c367e0150cb1d2251cf213c8）。保留初始尺度 ell(s)，给出任意 T≥s 的终端尾积分指数衰减 M ell(s)^gamma exp((gamma+theta)A) exp(-d(T-s))/d，d=kappa-(gamma+theta)eps>0。仍依赖同一真实源的范数主控、Bochner 可测性和实际选定轨道预算，尚未完成§2.13。没有重新验证11根，未将早稿当修订稿，未公开私有交接源码。

## 2026-12-07 终端尾误差验收与传播源联合差分
- CI 47734201789 job 146350311858 completed/success；直接查原始日志，integrated_clock_tail_bound 唯一 STRICT TARGET 仅 propext、Classical.choice、Quot.sound；接续后公共辅助5→6，历史11/13不变。
- 新候选 HBL/SelectedClockTransportDifference.lean commit 96c8eafabe14558aba0b27100997ca1ab89c8a21，两目标 transported_residual_difference_bound、integrated_clock_transport_difference。将差分拆成 P(F-J)+(P-Q)J；同一参考尺度与传播权下，源 Lipschitz L、传播差分 K、参考源界 M 给出有效系数 (L+KM)rho，结合已验尾界形成终端差分估计。必须提供实际两个传播源的可积性、算子范数差分、真实残差 Lipschitz 和轨道预算，故仍是条件接口，并非§2.13完整验证。严格工作流 commit 829db0afcd36837e7b154594126c9238cff9f9a0，待CI确认。未上传私有交接源码。源码包9209项SHA256成功；修订原稿仍未获得。

## 2026-12-07 联合差分严格通过，改为作用在具体源上的 Lipschitz 接口
- CI 47740813842（job 146371332925）失败于弃用 ContinuousLinearMap.sub_apply，两目标公理报告合格但不验收。修复提交 a9a49dcbe10b18ec8422ed55e919b9522943acf0；复验 CI 47741046765（job 146372068652）completed/Success，原始日志两个 STRICT TARGET 均仅 Classical.choice、Quot.sound、propext。接续公共辅助6→8，历史完整环境11/13不变。
- 真实 chirp 和尺度变换一般不在全 L² 的算子范数拓扑中连续。不能把先前抽象算子范数差分假设当成实际 PDE 已证。新增 HBL/SelectedClockSourcewiseDifference.lean（commit 0d7921195c9c4a25af218d5b5ae2c2f65c4d467f），两项候选：sourcewise_transport_difference_bound、integrated_clock_sourcewise_difference，以实际源 J 上的 ||P J-Q J|| 替代 ||P-Q|| 上界，余项系数由 L+KM 改为 L+K，其中 K 已包含源的矩/导数控制。严格工作流 c62cd512268c5d6c86daceb57e072ffd67b71f67，CI 47741304923 待验。仍须实际 chirp 与 dilation 的源加权矩/导数界、Fourier/物理空间回接、真实同一选定轨道、四区残差和有限层递推。
- 已实际重新核验交接包9209文件，并对照 2245 真实 Kummer 检查点；范数指数的 L²/齐次 H¹ 对应 theta=0/1（若使用平方范数，指数需相应翻倍），不混淆二者。不重跑11个历史证明根，不与v7计数合并，不上传私有检查点。修订稿原件仍未取得。

## 2026-12-07 具体源的联合差分验收，实际频率矩接续
- CI 47741304923（job 146372875385）completed/Success，逐项核查 sourcewise_transport_difference_bound、integrated_clock_sourcewise_difference，仅 Classical.choice、Quot.sound、propext；接续公共辅助8→10，历史整环境11/13不变。
- 对照 Dot 2045 已验标量 chirp 和 2245 传播权重，不重复计标量弦长界。独立公开新增 HBL/SelectedClockChirpMoment.lean，将 |r| |f(r)| 的 L² 矩直接用于实际频率积分：||(e^{iar²}-e^{ibr²})f/sqrt(1+r²)||_{L²(dν)}² ≤ |a-b|² ∫r²|f|² dν。2个候选目标为加权 MemLp 与积分平方界。首次 CI 47742204199 失败于绝对值与乘号连写词法错误，修订 26571286a06c5a2282a5466348a0e6d6185da053，复验 CI 47742563265 运行中。尚未回接真实传播算子伸缩、物理 Fourier Plancherel 或真实四区残差，不提前验收。未公开上传交接包私有文件。

## 2026-12-07 实际频率加权 chirp 差分严格验收
- CI 47742563265（job 146376923079）失败于缺少 memLp_two_iff_integrable_sq_norm 所在的 Mathlib.MeasureTheory.Function.L2Space 导入，首个目标公理报告合格但整批未验收。对照固定 Mathlib 源码，补充导入（commit dc28081d63a0cae9f6b636d80ca2f7ca66e5b305）。CI 47744405087 completed/Success；原始日志确认 weighted_chirp_difference_memLp、weighted_chirp_difference_sq 两个 STRICT TARGET 仅 Classical.choice、Quot.sound、propext。公共辅助10→12，历史原稿11/13不变。实际任意谱测度的积分平方界已证，尚需 Fourier 物理范数识别、伸缩差分、同一真实选定轨道及四区残差。未重验历史目标、未上传私有稿件。

## 2026-12-07 继续 §2.13：实际频率伸缩差分
- 对照原交接2245、独立公开账本，沿 chirp 矩估计接真实移动 Fourier 行中的 f(exp(-d)r)，不重复历史11个根。新增 HBL/SelectedClockDilationMoment.lean（初稿1fac2acfb4486be85422d6c6734cec6d7de6c4d4），三项目标：实际对数尺度导数、沿参数区间的源导数包络差分、任意谱测度 L2 积分平方界。首次 CI 47747208742（job 146391642224）失败于 G*(b-a) 和 (b-a)*G 顺序，首项目标公理合格但整批不验收。修订 fa4f89a4585504e6e3cffd539b70b4e42e112d1a，复验 CI 47747407939 尚未结束。辅助12、历史11/13不变。
- 该估计不预设全 L2 算子范数连续性，但仍需同一实际源满足沿尺度段的导数包络、Fourier/物理 Plancherel、真实传播子组合及四区残差相对增阶。私有修订 TeX 原件尚未取得，本轮不改早稿、不公开私有源码。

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

# 动态选择速率 Hartree §2.13｜独立接续账本（2026-12-07）
- 正式交接 START_HERE_CN.md：历史账本11/13（独立，不能与指定速率50环境相加）；固定基线 ef8c027de2485b9c4e166c97215743c4ef0c100d。源包已解包并通过 SHA256 清单。未重新启动11个历史根。私有修订 TeX 尚未取得，不以早稿替代。
- CI 47721062853（job 146308590663）completed/Success；逐一核查三个 STRICT TARGET：log_clock_integral、clock_trap_iff、weighted_clock_integrated_gate，均仅标准三公理。固定 Lean 4.35.0-rc3，Mathlib a98628e16c11f5167f16124105ddce53efa9bfe5。新增独立公开辅助3个，不计为§2.13完整通过。
- 新增公开候选 HBL/SelectedClockIntegratedTerminal.lean，提交 0dce0d4657cfab7b6a1b160deb3a798c68022236；独立严格工作流 5522890b21bd56424f5957a133deca062763ef38，CI 47727215379。两个目标：shifted_decay_integral、integrated_clock_terminal_bound。用积分尺度预算 A+eps(t-s) 及有效阻尼 d=kappa-(gamma+theta)eps>0 推出抽象 Bochner 终端界 M ell(s)^gamma exp((gamma+theta)A)/d。尚未验收，不计入通过数。
- 保持真实四区残差、参数 Lipschitz、同一 Cramer 选定轨道、实际 Fourier/物理接合为未闭合项；抽象输入的 Bochner 可测性和范数界不能替代真实源的验证。不公开上传私有交接源。

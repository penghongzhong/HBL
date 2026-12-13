# Hartree v7｜Codex 24 小时接续入口（R75，2026-12-13）

## 1. 固定历史与工作入口

- [不可改动的 R74 严格通过备份分支](https://github.com/penghongzhong/HBL/tree/hbl-v7-r74-verified-archive-20261213)，固定提交 [5c344e7915becb230a227658541489151debfb5c](https://github.com/penghongzhong/HBL/commit/5c344e7915becb230a227658541489151debfb5c)；[严格 CI 49122627136](https://github.com/penghongzhong/HBL/actions/runs/49122627136) 已成功。
- [独立 Codex 开发分支](https://github.com/penghongzhong/HBL/tree/hbl-v7-r75-codex-20261213)，从 R75 提交 [06014acd0f9f313e85114318a4efadffa6e148ef](https://github.com/penghongzhong/HBL/commit/06014acd0f9f313e85114318a4efadffa6e148ef) 接续，不重写历史、不删除旧分支、不 force push。
- [R75 最新主源码](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50RateConnection.lean)；[R75 失败 CI 49122788557](https://github.com/penghongzhong/HBL/actions/runs/49122788557)。源码在原文件末尾追加，R51–R74 的通过代码均保留。
- [原开发分支](https://github.com/penghongzhong/HBL/tree/hbl-v7-r31-final-connection)，不在该分支进行新的 Codex 修改。
- [R14 原始审计口径](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/RESUME_20261211_R14_CN.md)；[历史 R28 ledger](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/R28SixModuleLedger.lean)；[全部历史文件目录](https://github.com/penghongzhong/HBL/tree/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7)。
- R14 中文原稿仍在 ChatGPT 文件库，文件名 Hartree_v7_R14_Existence_CN_20261211.md / .tex / .pdf；仓库内已有相应审计笔记与 R34–R56 研究记录。本次不把文件库的原稿擅自公开上传。

### 历史证明路线索引（全部固定到同一个 R75 提交）

| 用途 | 文件 |
|---|---|
| 最短存在性主链 | [R49 MinimalExistence](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R49_MinimalExistence_CN.md) |
| 残差、源项与消除静态内逆 | [R50 MinimalResidual](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R50_MinimalResidual_CN.md)、[R51 ForcedEnergy](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R51_ForcedEnergy_CN.md) |
| 真实外校正与定标 | [R52 IntegratedOuter](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R52_IntegratedOuter_CN.md)、[R53 FiniteCalibration](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R53_FiniteCalibration_CN.md)、[R56 CutoffCenter](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R56_CutoffCenter_CN.md) |
| 真实密度与中心势差 | [R37 CenteredResidual](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R37_CenteredResidual_CN.md)、[R38 DensityConnection](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R38_DensityConnection_CN.md) |
| 有限终端、一阶能量、射击 | [R40 FiniteTube](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R40_FiniteTube_CN.md)、[R41 JointShooting](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R41_JointShooting_CN.md)、[R42 SpectralCoercivity](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R42_SpectralCoercivity_CN.md)、[R43 Hyperbolic](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R43_Hyperbolic_CN.md)、[R47 RelativeEnergy](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R47_RelativeEnergy_CN.md)、[R48 RadialVirial](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R48_RadialVirial_CN.md) |
| 高频与紧性 | [R35 HighFrequency](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R35_HighFrequency_CN.md)、[R45 FrequencyIntegral](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R45_FrequencyIntegral_CN.md)、[R46 MovingFrequency](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R46_MovingFrequency_CN.md)、[R34 Compactness](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/HBL/V7/Original50_R34_Compactness_CN.md) |

## 2. 冻结目标与诚实统计

证明实际三维径向聚焦能量临界 Hartree 方程
i u_t + Δu + (3/π²)(|x|⁻² * |u|⁴)|u|²u = 0
存在 T>0 和径向 u ∈ C([0,T);H²) ∩ C¹([0,T);L²)，sup_{t<T}||∇u(t)||₂ < ∞，并且

lim_{t↑T} (T−t)² ||Δu(t)||₂ = 3√5π/8.

要求真实 Sobolev 温和解及实际 PDE，不能用假定存在的解、预设线性传播数据、抽象方程或条件速率判据替代。不要求强辐射终值、绝对二阶误差 o(1) 或不必要的高阶轮廓细节。不能改变 PDE、指定速率或把存在性当作假设。

原 50 项不重拆、不改分母。历史 49/50 是条件修订稿口径，不是无条件证明进度：R14 记录明确第1项精确解存在性未通过，第50项按充分条件计入；原始不改陈述口径历史为22/50，R9保留构造要求为48/50。R11 条件化得到的50/50不能计为原定理证明。以上是历史记录，不是本次冷构建的计数。最终须重新核对主定理依赖和逐项 ledger，不得以新增辅助引理数量提高通过比例。

## 3. 已核验的最高基线与立即修复项

R74 严格 CI 49122627136 成功：R51–R74 当前主文件及其导入依赖重放通过，主要声明仅依赖 propext, Classical.choice, Quot.sound。R74 构造了傅里叶 L² 乘相位群、等距性、强连续性、完整 H² Bessel 坐标实现与满射性。尚未完成实际 Schrödinger 生成元的分布方程验证或真实 Hartree 非线性局部流。

R75 首先修复 49122788557 的真实日志：
1. r75_free_joint 的两处 Tendsto.norm 结果已经是 Tendsto，删除多余 .tendsto；
2. r75_interaction_lip 的 hN.dist_le_mul 需要显式给出两个点及其成员证明，按当前 mathlib API 修正；
3. r75_local_duhamel 出现 deterministic timeout，调整局部 maxHeartbeats，必要时将复杂表达式显式 change/分步证明；不能靠关闭 lint 或 sorry；
4. 修完后实际重编，逐条审计 r75_free_joint、r75_local_flow、r75_local_duhamel。旧失败日志的“does not depend on any axioms”可能来自失败声明，不算证明通过。

## 4. 反向依赖推进优先级

**B（首要）：真实有限终端演化。** 完成 R75；使用已证明的 R74 群及 Mathlib FourierMultiplier、Sobolev API 验证自由方程生成元；构造实际 Hartree 非线性在 H² 坐标上的映射，证明有界球局部 Lipschitz 与范数界。R49 的核分裂 K_near∈L¹、K_far∈L² 及密度 H²∩W^{2,1} 证明给出直接路线。可使用 Mathlib 已有 convolution、Fourier、Sobolev、ODE 理论，但须落实实际类型与等式。将实际 N 代入 R75，得到真实局部温和流及初值连续依赖，再接 R41/R47/R51 统一能量、谱强制性、反向射击及有限终端极限；不再以 LinearData 作为构造入口。

**A（并行必要）：真实近似场及总残差。** 只证明 R51 带源能量需要的实际范数：||∇(τ⁻⁶F−G_i)||₂ ≲ τ^{1/4} log^P(2/τ)，||ΔF||₂ ≲ τ⁶ log^P(2/τ)。保留实际基础轮廓 A,A₂,B,C₃ 与外校正，复用已验证 R53–R73 的定标、密度与近远场微分。不得将实际轮廓或残差再次当成最终存在性的输入。R51 已删去最后的静态 Fredholm 逆，不再补此支线。

**合流：** 同一真实近似场 + 真实有限终端解 + 统一误差 → 局部紧性、真实 PDE 极限、H² 温和性 → R33/R49 相对二阶误差与已验证的精确泡速率。最终证明存在性，而不仅证明条件蕴含。

## 5. 环境与重放

固定 Lean 4.35.0-rc3，mathlib a98628e16c11f5167f16124105ddce53efa9bfe5。首先检查 lean-toolchain、lake-manifest.json 与 [原 CI 文件](https://github.com/penghongzhong/HBL/blob/06014acd0f9f313e85114318a4efadffa6e148ef/.github/workflows/v7-r31-final-connection.yml)。

```bash
git clone https://github.com/penghongzhong/HBL.git
cd HBL
git checkout hbl-v7-r75-codex-20261213
set -o pipefail
lake exe cache get
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = a98628e16c11f5167f16124105ddce53efa9bfe5
lake build HBL.V7.Original50Criterion HBL.V7.R28SixModuleLedger HBL.V7.Original50Virial HBL.WeightedVolterraAMinus HBL.V7.MultipoleTwoRadius Mathlib.Analysis.Calculus.ParametricIntegral Mathlib.Analysis.Distribution.Sobolev Mathlib.Analysis.ODE.ExistUnique
lake env lean -j1 --trust=0 -DwarningAsError=true HBL/V7/Original50RateConnection.lean | tee r75.log
! grep -E 'sorryAx|error:' r75.log
```

如果依赖尚未安装，按原 CI 的固定版本流程执行 lake update 后核对 mathlib SHA。可在本地优先编译，使用新分支上的 CI 时须让 workflow push 分支过滤器包含该分支或手动 workflow_dispatch；保留原分支的 CI。不得修改工具链来回避证明或使用新增公理、sorry、admit、unsafe 规避内核。

## 6. 24 小时执行约定

从本入口连续推进，以实际可用的 Codex 运行时长和 24 小时预算为上限。只有真实主定理、逐项口径及完整严格编译、公理审计通过，才提前结束并报告完成。不要在一次成功编译或一个辅助引理后自行停止。每完成实质步骤及时在独立分支提交，维护 PROGRESS.md（已核验 commit/日志、严格依赖树、实际阻塞、下一步），保留可回退通过版本；每小时更新一次记录即可，不为了报告而中断主线。遇到环境运行上限、无法取得真正证明或到达24小时，保存当前最高通过版本、失败日志和精确交接指令，如实报告未闭合项。不得声称后台已持续运行或提前保证解决开放问题。

最终交付：真实主定理的 Lean 声明、可编译源码、完整命令与日志、逐项 ledger、主定理 #print axioms，以及必要的纸面证明修订说明。

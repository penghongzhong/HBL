# Hartree v7 Lean 验证进度

## 2026-12-13 08:36（America/Phoenix）

工作分支为 `hbl-v7-r75-codex-20261213`。从只增加交接文件的 `04ab4daa233eb2066b0c61a415b3146d58df3fd1` 接续。原 50 项定理环境沿用 R14 的口径。旧版 `49/50` 属于含充分条件结论的历史修订稿统计。本轮未重算原 50 项，未通过精确解存在性和最终主定理。

目标为实际三维径向聚焦能量临界 Hartree 方程在某个 `T > 0` 上有 `C([0,T); H²) ∩ C¹([0,T); L²)` 温和解，梯度范数一致有界，且 `lim (T−t)² ‖Δu(t)‖₂ = 3√5π/8`。

### 严格编译记录

| 版本 | 核验结果 |
| --- | --- |
| `5c344e7915becb230a227658541489151debfb5c` | [R74 严格 CI 49122627136](https://github.com/penghongzhong/HBL/actions/runs/49122627136) 成功。完整 H² Bessel 坐标与自由相位群已核验。 |
| `06014acd0f9f313e85114318a4efadffa6e148ef` | [原 R75 CI 49122788557](https://github.com/penghongzhong/HBL/actions/runs/49122788557) 失败。两处连续性投影、Lipschitz API 及 Duhamel 化简超时已复现。 |
| `f20b683d2ab330ca00412fe9e4863dd69a808f1c` | [CI 49126552584](https://github.com/penghongzhong/HBL/actions/runs/49126552584) 失败。`r75_free_joint`、`r75_interaction_lip`、`r75_local_flow` 报告 `propext, Classical.choice, Quot.sound`。`r75_local_duhamel` 在 `whnf` 超时。 |
| `1d13fad9339e79bfece5abb8acedec4fa062e4c7` | [CI 49127864621](https://github.com/penghongzhong/HBL/actions/runs/49127864621) 失败。`r75_free_interaction_integral` 在被积函数的应用处需要先显式化简，`r75_local_duhamel` 仍在 `whnf` 超时。 |

CI 使用 Lean `4.35.0-rc3` 和 mathlib `a98628e16c11f5167f16124105ddce53efa9bfe5`。R74 分支保持原提交。未把失败声明的空公理报告视作通过。

### 主定理闭合树

```text
实际径向 Hartree 二型爆破解存在，且达到原指定速率 [未闭合]
├─ 基态实际 Δ 范数及相对二阶误差推出速率 [R28/R33 核验]
├─ H² 局部温和流与实际 PDE [未闭合]
│  ├─ 自由 Fourier 相位群及全 H² 实现 [R74 核验]
│  ├─ 相互作用坐标 Picard 流 [R75 相关声明核验]
│  ├─ Duhamel 积分 [R75 当前编译阻塞]
│  ├─ 自由轨道物理 L² 强导数及分布 Laplacian [草稿]
│  └─ 实际七次 Hartree 非线性 H² 闭合、局部 Lipschitz、径向性 [缺]
├─ 同一实际近似场及总残差 [未闭合]
│  ├─ R53–R73 的定标、四次密度和近远势微分 [局部结论已核验]
│  ├─ A、A₂、B、C₃ 的实际构造、正则性和时空包络 [实例化缺]
│  ├─ R52 时间原函数外校正、粗外壳估计及重新定标 [实际衔接缺]
│  └─ R51 的梯度定量余项与二阶粗残差 [实际总场结论缺]
├─ 真实有限终端解的统一演化 [未闭合]
│  ├─ R42/R43 的实际 PDE 双曲特征对和谱强制性 [谱恒等式缺]
│  ├─ R47/R48/R51 的真实相对能量及源项 [实际时间估计缺]
│  ├─ R35/R45/R46 的非线性混合界和移动高频预算 [实际 PDE 衰减缺]
│  └─ R40/R41 的联合射击 [已有标量判据，实际轨道输入缺]
└─ R49 有限终端极限 [未闭合]
   ├─ 补偿主泡的物理 L² 界 [已核验]
   └─ 局部紧性、真实非线性极限、H² 温和性与弱下半连续传递 [缺]
```

R51 的能量路线保留中心源，R52 积分外校正免去外区首项精细构造。当前实际残差目标为 `‖∇(τ⁻⁶ F − Gᵢ)‖₂ ≲ τ^(1/4) log^P(2/τ)` 和 `‖ΔF‖₂ ≲ τ⁶ log^P(2/τ)`。R49 末端只需相对二阶误差及真实 PDE 的局部紧性回接。历史条件判据留作历史，最终主链须在实际场与同一族有限终端解上落实。

## 2026-12-13 09:04（America/Phoenix）

R75 已完整通过严格 CI。最高通过提交为 [`2e7421fc4cbad19aba31bef8a09883de80734b64`](https://github.com/penghongzhong/HBL/commit/2e7421fc4cbad19aba31bef8a09883de80734b64)，对应 [CI 49130791782](https://github.com/penghongzhong/HBL/actions/runs/49130791782)。`lake env lean -j1 --trust=0 -DwarningAsError=true HBL/V7/Original50RateConnection.lean` 成功。`r75_free_joint`、`r75_interaction_lip`、`r75_local_flow`、`r75_local_duhamel` 的 `#print axioms` 均只列出 `propext, Classical.choice, Quot.sound`。

Duhamel 超时定位到连续性复合时反复展开 `Lp` 相位乘子。给出显式的时间与状态映射后证明完成。已删除定位用诊断语句，严格 linter 保持启用。R74 备份保留，原 50 项口径及目标未改。R75 的 `N` 仍是满足连续性、局部 Lipschitz 和大小界的坐标映射参数。

[`9c82e993bf50bd2c6a93ded393d1903ddf6295c7`](https://github.com/penghongzhong/HBL/commit/9c82e993bf50bd2c6a93ded393d1903ddf6295c7) 提交了自由轨道的物理 `L²` 代表元、分布 Laplacian、强时间导数及同一状态的有界连续代表元。由 [CI 49131361727](https://github.com/penghongzhong/HBL/actions/runs/49131361727) 严格重放，本快照不计入通过。真实 Hartree `L²` 实现、光滑远核与可积余核拆分、`L¹ × L²` 卷积及 `H²` 乘法仍在工作区草稿中。

```text
无条件实际存在性与原指定速率 [未闭合]
├─ 速率常数 3√5π/8 与相对误差判据 [R28/R33 已核验]
├─ 实际局部流 [未闭合]
│  ├─ 自由群、完整坐标、抽象 N 的局部流和 Duhamel [R74/R75 严格通过]
│  ├─ 实际自由轨道物理 L² 强导数及 Sobolev 有界代表元 [R76/R77 编译中]
│  └─ 实际 N 的 H² 实现与有界球估计、代入 R75、径向强方程 [待证]
├─ 实际近似场及总残差 [未闭合]
│  ├─ 基础 A、A₂、B、C₃ 和外区原始残差的包络 [待实例化]
│  └─ R53 有限定标、R52 时间积分校正、R37/R38 中心差汇入 R51 [待汇合]
├─ 同一真实有限终端轨道的统一演化 [未闭合]
│  ├─ 实际谱对、低频相对能量、真实移动高频能量及源项 [待形式化]
│  └─ 真实轨道满足 R40/R41 的联合射击条件 [待证]
└─ R49 局部紧性、真实非线性极限、温和解与弱范数速率传递 [待证]
```

下一步先把 `H²` 坐标的乘法和实际势实现接上。光滑核取 `(1+|x|²)⁻¹`，对可积余核的导数由密度承担，对光滑核的导数由核承担。证明七次映射在有界球的 `H²` 局部 Lipschitz 界后，才能将实际 Hartree 方程代入已通过的 R75。

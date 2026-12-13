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

## 2026-12-13 10:04（America/Phoenix）

最高严格通过提交为 [`ae80315af01a3fbe2f2194e62a42eb77f149da1f`](https://github.com/penghongzhong/HBL/commit/ae80315af01a3fbe2f2194e62a42eb77f149da1f)，对应 [CI 49136302992](https://github.com/penghongzhong/HBL/actions/runs/49136302992)。R76–R77 独立通过 [CI 49133536629](https://github.com/penghongzhong/HBL/actions/runs/49133536629)。各新增已核验主声明的公理依赖仅为 `propext, Classical.choice, Quot.sound`。历史通过提交完整保留。

R76 给出了物理 `L²` 代表元、分布 Laplacian 和自由轨道强时间导数。R77 给出了同一状态的有界连续代表元。R78–R81 建立了实际 Cartesian Hartree 非线性在物理 `L²` 的实现、可积卷积估计、`H²` 乘法，以及由 `L²` 分布 Laplacian 恢复 `H²`。Windows 本地取得官方同版本 Lean 和全部固定 mathlib 缓存，正在实编项目依赖。

R82–R85 第二次回放 [CI 49137213945](https://github.com/penghongzhong/HBL/actions/runs/49137213945) 记录了两个光滑核证明问题和一条 linter 问题。R83 平移、R84 卷积和 R85 共轭声明的审计均只列出三个标准依赖，完整文件当时未通过。三个问题已针对性修订，第三次严格回放 [CI 49137798557](https://github.com/penghongzhong/HBL/actions/runs/49137798557) 在运行。R86–R91 的实际 `H²` 非线性、有界球估计、Duhamel 强方程及径向唯一性有草稿，尚未计入通过。

```text
无条件实际径向 Hartree 二型爆破解与原指定速率 [未闭合]
├─ 从同一解的相对二阶误差推出速率 3√5π/8 [R28/R33 严格已核验]
├─ 实际径向 H² 局部流及 L² 强方程 [未闭合]
│  ├─ H² 自由群、抽象 Duhamel、实际物理 L²/Laplacian 及强自由导数 [R74–R77 通过]
│  ├─ 真实非线性物理 L²、H² 乘法和 Sobolev 图判据 [R78–R81 通过]
│  ├─ 光滑远核 H²、平移、Bochner 卷积、共轭 [R82–R85 第三次严格回放]
│  └─ 真实 N 的 H² 局部 Lipschitz、代入 R75、同一解的 C¹ 与径向性 [R86–R91 草稿]
├─ 同一实际近似场与总残差 [未闭合]
│  ├─ R53–R73 已有密度、定标和核差组件
│  ├─ 实际 A、A₂、B、C₃ 与辐射场的包络，内区代数消去及原始外区粗残差 [缺]
│  └─ R52 时间原函数外校正和三次重新定标汇入 R51 的一阶精细、二阶粗残差 [缺]
├─ 实际有限终端统一演化 [未闭合]
│  ├─ 实际 Hamilton 谱对与强制性、带源相对能量和径向 virial [缺实际恒等式及界]
│  ├─ 混合非线性与移动高频预算 [缺实际衰减]
│  └─ 已有有限维联合射击判据 [缺同一族实际轨道输入]
└─ R49 局部紧性、真实 PDE/温和方程传极限及弱下半连续速率传递 [缺]
```

仍沿 R51–R53 精简实线路线。实际残差需在同一 (F) 上验证 `‖∇(τ⁻⁶F−Gᵢ)‖₂ ≲ τ^(1/4) log^P(2/τ)` 以及 `‖ΔF‖₂ ≲ τ⁶ log^P(2/τ)`。原 50 个环境与最终无条件陈述的口径保持，未给出新的通过比例。

## 2026-12-13 11:04（America/Phoenix）

最高完整严格通过提交为 [`ee53705201ac7fa3e0b5b9a6585d5d23ed28ad3f`](https://github.com/penghongzhong/HBL/commit/ee53705201ac7fa3e0b5b9a6585d5d23ed28ad3f)，对应 [CI 49142385844](https://github.com/penghongzhong/HBL/actions/runs/49142385844)。此轮通过真实首阶修正 A 的原点、方程、定标尾界，虚部 B 的实际相位通道方程，真实二阶源的径向势界，以及实际势的局部稳定性和连续性。所审计的新声明仅依赖 `propext, Classical.choice, Quot.sound`。

本小时独立通过的历史检查点已保留。[CI 49137798557](https://github.com/penghongzhong/HBL/actions/runs/49137798557) 验证远核 H²、平移、卷积、共轭。[CI 49139281016](https://github.com/penghongzhong/HBL/actions/runs/49139281016) 验证实际七次 Hartree 非线性及 H² 温和流在物理 L² 中的 C¹ 强方程。[CI 49140651352](https://github.com/penghongzhong/HBL/actions/runs/49140651352) 验证径向性和同一 Duhamel 流对时间、初值的联合连续性。原 50 个环境的口径未变。

真实二阶源通过先减去自由双重原函数、再接入历史实际 H-plus 仿射逆的路线在编译。第二次回放 [CI 49143753457](https://github.com/penghongzhong/HBL/actions/runs/49143753457) 中，双重原函数、物理方向导数、梯度范数及外校正残差恒等式的单项公理输出仅有三个标准依赖。全文件仍因二阶逆余下的规范化、合取投影、零点连续性和 linter 问题未过。修订已提交 [`32cdcdafe9ae127663c993b54f501b93d18934b2`](https://github.com/penghongzhong/HBL/commit/32cdcdafe9ae127663c993b54f501b93d18934b2)，第三次严格回放 [CI 49144335456](https://github.com/penghongzhong/HBL/actions/runs/49144335456) 已排队。Windows 固定版本工具链和全部 mathlib 缓存已就绪，正在编译完整历史依赖图。

```text
无条件实际径向 Hartree 二型爆破解与原指定速率 [未闭合]
├─ 原速率常数 3√5π/8 与相对二阶误差蕴含速率 [R28/R33 通过]
├─ 真实径向 H² 局部温和解、L² 强方程、初值连续依赖 [R74–R93 通过]
├─ 同一实际近似场及总残差 [未闭合]
│  ├─ A 的实际方程、原点延拓和定标尾界，B 的相位通道方程 [通过]
│  ├─ A₂ 的真实二阶驱动源及大小、真实径向势连续性 [通过]
│  ├─ A₂ 实际椭圆解、静态二次取消、物理梯度与外校正公式 [第三次严格回放]
│  ├─ B 的包络、C₃ 的实际构造、辐射场、自相似补偿和时空包络 [待闭合]
│  └─ 实际原始外区粗界、平滑外区时间积分及重定标、R38 内区和 R51 总残差 [缺]
├─ 同一有限终端轨道的统一演化 [未闭合]
│  ├─ 历史实际谱隙及定量负方向转移 [通过]
│  ├─ 实际 H₋ 的自伴实现、物理 K 的紧性与两端谱界、双曲特征对 [缺]
│  ├─ 带源相对能量、径向 virial、混合非线性与移动高频预算 [缺实际 PDE 估计]
│  └─ 有限维射击判据已有 [缺同一族实际解的演化输入]
└─ R49 有限终端极限 [未闭合]
   ├─ 密度远尾控制下的真实 Hartree 势局部稳定性 [通过]
   └─ 实际轨道局部紧性、完整非线性和温和方程传极限、弱下半连续速率传递 [缺]
```

保留 R51 所需的一阶精细余项和二阶粗余项。谱支线复核确认可直接利用实际 Hessian 的第一正弦负向量及紧支径向核心的已证明稠密性。该负方向仍需在 R43 的实际自伴相位算子型域中接入。下一次只在完整严格通过后提高已通过提交。

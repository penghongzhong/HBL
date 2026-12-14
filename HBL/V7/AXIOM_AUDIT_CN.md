# v7 Hartree 外部公理依赖审计

## 严格核验快照

R246 严格编译通过。主文件的 268 条公理查询按源码顺序逐条匹配。263 条只使用 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`，另外 5 条各使用下列一项外部输入。该次严格编译使用 Lean 4.35.0-rc3、固定 mathlib 提交、`--trust=0` 与警告即错误。严格日志中没有 `sorryAx`，主文件没有 `sorry` 或 `admit`。[主文件快照](https://github.com/penghongzhong/HBL/blob/ef9dfb45263550cd0b50b2037bfca8f896dcf890/HBL/V7/Original50RateConnection.lean) · [严格 CI](https://github.com/penghongzhong/HBL/actions/runs/49266799556)

## 外部输入与传递使用

### `r182_li_liu_tang_xu_prop_2_14_and_cor_2_17`

Li、Liu、Tang、Xu，*Dynamics of radial threshold solutions for generalized energy-critical Hartree equation*，*Forum Mathematicum* 37 (2025)，1469–1502。命题 2.14(a,b) 和推论 2.17 专化到维数 3、核指数 2、Hartree 幂 4。强制性输入限于径向 Schwartz 测试。文献的 Riesz 系数为 $1/(2\pi^2)$。Lean 对宽度为一的平衡泡使用振幅因子 $6^{1/6}$，证明两条实际 Hessian 公式中的归一化系数为 $3/\pi^2$，并把 Schwartz 模态接入实际物理 $H^2$ 坐标。[命题及归一化原文](https://arxiv.org/pdf/2310.14646v2#page=13)

传递使用该项的查询

- `r182_actual_radial_spectral_data`
- `r182_actual_radial_hyperbolic_pair`
- `r183_actual_hyperbolic_mode_in_H2`

### `r185_lieb_inverse_square_HLS`

Lieb，*Sharp constants in the Hardy-Littlewood-Sobolev and related inequalities*，*Annals of Mathematics* 118 (1983)，349–374，式 (1.1)–(1.2)。使用三维非归一化逆平方卷积的 $L^{3/2}\to L^3$ 有界性。Lean 用实际四次密度和三次因子推导 Hartree 的 $L^6\to L^{6/5}$ 界，并应用到 $H^2$ 流的物理代表。[出版方条目](https://annals.math.princeton.edu/1983/119-2/p05) · [公式原文](https://www1.cmc.edu/pages/faculty/MONeill/Math%20138/papers138/Lieb.pdf#page=2)

传递使用该项的查询

- `r185_actual_Hartree_critical_dual_bound`
- `r185_actual_H2_Hartree_critical_dual_bound`

## 主定理状态

真实有限终端解族的温和极限与指定速率回传已在统一先验界下通过严格编译，只使用 Lean 标准公理。实际总残差、统一先验界与射击仍待证明。最终存在性定理及其传递公理审计尚未闭合。

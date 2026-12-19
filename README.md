# 连续排列模式的 Lean 4 证明

Lean 4.33.1，Mathlib v4.33.1。主结果是对 Elizalde–Noy 问题 7.2 的反例。第二个模式 2143 的成果和待证条件单独列在下文。

## 直接查看主结论

[Radius.lean](Radius.lean) 的最后一个定理为

```lean
theorem no_entire_extension :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ᶠ z in 𝓝 (0:ℂ), f z = (egf z)⁻¹
```

这里 egf 是由真实避免排列数定义的复指数生成函数。条件只要求在原点的某个邻域相等，故定理也排除了把这个函数芽解析延拓成整函数的可能。无须假定簇公式、有限精度数值结果或解析延拓的存在。

问题来源见 [Elizalde 与 Noy 第 373 页问题 7.2](https://web.mat.upc.edu/marc.noy/uploads/2013/05/clusters.pdf#page=23)。

## 264153 的证明路线

| 文件 | 已验证内容 |
|---|---|
| [Local.lean](Local.lean) | 零起始下标的窗口不等式为 w₃ < w₀ < w₅ < w₂ < w₄ < w₁。按位置读出的相对秩为 264153。证明允许的重叠位移只能为 3 或 5。 |
| [Cancel.lean](Cancel.lean) | 对任意长度、任意词，按最早出现位置将带符号的切分项成对消去。 |
| [Rank.lean](Rank.lean) | 有限线序的秩标准化，对两个位置区间分别重排，推导均匀排列的平均公式。 |
| [EGF.lean](EGF.lean) | 对所有排列平均，证明形式幂级数乘积等于 1，得到倒数的每阶系数。 |
| [Colors.lean](Colors.lean) | 八级周期见证和单射。把每个排列编码为一个满足链条件的排列及一个八色函数，故 n! ≤ tileCount(n) · 8ⁿ，其中 n = 8k+9，k 从 0 起。 |
| [Radius.lean](Radius.lean) | 证明 1 ≤ R ≤ 8。用绝对收敛的柯西乘积把形式倒数与原点附近的复函数倒数相连，再用整函数的泰勒展开唯一性得出矛盾。 |

形式化覆盖第一篇第 2 节的反例及其解析含义。第一篇后面的通用阈值判据、偶数长度的反例族和负实轴奇点推论未在此工程中形式化。

## 2143 的证明范围

[Beaton、Conway 与 Guttmann 第 19 页](https://arxiv.org/pdf/1704.08839#page=19) 的 4.III 类对应连续模式 2143。以下结果分为无条件结果和条件推论。

### 无条件定理

- [Weighted.lean](Weighted.lean) 和 [Clusters.lean](Clusters.lean) 从位置不等式和出现次数出发。P2143.weighted_inverse 对所有复数 u 证明加权形式倒数等于 1 − X − clusters(u−1)。
- [LongChain.lean](LongChain.lean) 证明每个非零簇贡献都迫使出现长度至少 n/3 的递增子序列。固定 s 个位置递增的排列数乘以 s! 至多为 n!。
- [Entire.lean](Entire.lean)、[Growth.lean](Growth.lean)、[Germ.lean](Germ.lean) 证明倒数展开半径为无穷，其和在全复平面可微，在原点附近等于实际加权指数生成函数的倒数。P2143.cubic_bound 还证明了全平面上界

$$
|\omega(u,z)|\le 1+|z|+2\exp\big((1+4(1+3|u-1|)|z|)^3\big).
$$

这是粗上界，只能给出阶至多为 3。

### 2143 的非 D 有限性还缺什么

本版的入口是 [Backward.lean](Backward.lean) 中的 `P2143.Laplace.reduction_system`。目标是避免情形 $u=0$ 下的倒数函数芽。Lean 证明了下列条件蕴涵，尚未证明全部前提。

```lean
theorem reduction_system (V : ℕ → Row)
    (rep : ∀ᶠ x in atTop, Representation x)
    (fixed : ∀ k, Expansion (L k) (V k))
    (degree : ∀ k j m, k < m → (V k j).coeff m = 0) :
    ¬ DFiniteAtZero (omegaFun 0)
```

设 $r=e^{2x}$，$s=r^3$，$t=-r^2$，$p(a)=a(1-a)$。需要补齐两部分。

1. **组合表示** `rep`。对每个充分大的 $x$，从 2143 簇构造函数 $v,w$，满足 $v(1)=w(1)=0$，在 $[0,1]$ 上满足
   $v'=-(1-a)-s p(a)v-w$ 和 $w'=-t v$，并证明
   $\operatorname{Re}\omega(0,-r)=1+r+r^4\int_0^1 a v(a)\,da$。
   精确的正则性条件见 `System`。`Representation` 包含函数值相等的条件，单独证明微分方程有解还不够。
2. **固定层展开** `fixed` 与 `degree`。对每个 $k$ 构造实多项式列 $V_{k,j}$，使 $L_k(x)=\sum_{j=0}^n e^{-jx}V_{k,j}(x)+o(e^{-nx})$ 对所有 $n$ 成立，并证明每个多项式的次数至多为 $k$。`Expansion` 用递推余项趋于零表达该条件。仅有上下界无法给出完整展开。

### 已经核验的归约步骤

- [Phase.lean](Phase.lean)、[Pairs.lean](Pairs.lean)、[Layers.lean](Layers.lean) 定义嵌套积分 $D_k$ 和 $L_k(x)=s^{k+2}D_k(s)$。当 $x\ge0$，有 $|L_k(x)|\le9[24e(1+3x)]^k$。这个界对所有 $k$ 同时成立。
- [Lower.lean](Lower.lean)、[Band.lean](Band.lean)、[Leading.lean](Leading.lean) 在端点附近分段积分。对每个固定 $k$，存在 $c_k>0$，使充分大的 $x$ 满足 $c_kx^k\le L_k(x)$。因此只要上面第二项成立，$V_{k,0}$ 的 $k$ 次项系数就非零。无需另行假定精确首项常数。
- [Iteration.lean](Iteration.lean)、[Resolvent.lean](Resolvent.lean)、[Backward.lean](Backward.lean) 用积分因子导出积分方程，证明迭代余项按几何级数衰减，从 `rep` 推出
  $r^2e^{-s/6}(\operatorname{Re}\omega(0,-r)-1-r)=\sum_{k\ge0}(-1)^ke^{-2kx} L_k(x)$。
- [Resum.lean](Resum.lean) 证明无穷求和的尾项估计和逐层合并。合并后第 $2k$ 项首次出现非零的 $k$ 次幂系数。
- [Weak.lean](Weak.lean)、[WeakRows.lean](WeakRows.lean)、[Independence.lean](Independence.lean) 通过对求导封闭的余项类证明各阶导数对 $\mathbb R[e^x]$ 线性无关。只需要函数值的展开，避免了直接对小量估计求导。
- [Triangular.lean](Triangular.lean)、[Gauge.lean](Gauge.lean)、[Holonomic.lean](Holonomic.lean)、[Reduction.lean](Reduction.lean) 处理变量替换、归一化和复方程向实轴的限制。`DFiniteAtZero` 允许任意复多项式系数，只要求方程在原点附近成立。`P2143.not_dfinite_of_expansion` 也可以直接用于满足 `Staircase` 的归一化展开。

[Tower.lean](Tower.lean)、[Obstruction.lean](Obstruction.lean) 和 [Bridge.lean](Bridge.lean) 保留了早期需要导数展开的条件推论。上面的新归约不需要这项额外前提。2143 的非 D 有限性尚未无条件证明。一般权重的非 D 有限性、精确阶与型、零点分布均未完成形式化。

## 编译与核验

在工程目录执行

```powershell
lake exe cache get
lake build
lake env lean Verify.lean
```

已配置相同依赖的工作区可直接从第二条开始。首次在其他机器解压时需要安装 elan 并下载工具链和依赖。本地编译通过目录联接复用同一工作区 LeanMath 的依赖缓存，发布包不含缓存、目录联接或编译产物。lake-manifest.json 锁定依赖版本。

[Verify.lean](Verify.lean) 打印关键定义、定理签名及公理列表。[build.txt](build.txt) 和 [axioms.txt](axioms.txt) 保存实际构建与检查输出。公理检查不能替代检查命题本身，尤其要核对 reduction_system 的三个显式前提。Lean 不验证文献优先权。

## 独立文件

[Example264153.lean](Example264153.lean) 合并了反例所需的六个源文件，仅导入 Mathlib，可复制到相同版本的 Mathlib 工程。另有 [AllInOne.lean](AllInOne.lean) 合并了两个课题的全部证明。它们和分模块版声明相同，任选一种使用，不要在同一文件同时导入重复的声明。

```powershell
lake env lean Example264153.lean
lake env lean -o .lake/build/lib/lean/AllInOne.olean AllInOne.lean
lake env leanchecker -v AllInOne
```

以上命令在 lake build 完成后执行。leanchecker 调用 Lean 自身的内核重放项目声明，不是另一套独立证明系统。

# Hirzebruch–Riemann–Roch and the index theorem

This optional Lean package proves [Hirzebruch–Riemann–Roch and Noether's formula](../MainTheorems.md#hirzebruchriemannroch-and-noethers-formula) using the global Atiyah–Singer index theorem. It depends on the [core](../README.md). Importing `ComplexGeometry` alone does not compile the index library.

## Use the theorem

In a downstream `lakefile.toml`, use the full commit hash in place of `<commit>`. This dependency also makes the core at the same revision available.

~~~toml
[[require]]
name = "complex_geometry_hrr"
git = "https://github.com/callitanything/lean-complex-geometry"
rev = "<commit>"
subDir = "hrr"
~~~

Match [Lean](lean-toolchain) and the [Mathlib pin](../lakefile.toml). Run `lake update complex_geometry_hrr` and `lake exe cache get` in the downstream project, then build the module that uses the theorem. Avoid a second copy of `AtiyahSinger` on the Lean search path.

~~~lean
import ComplexGeometryHRR

#check ComplexGeometry.hirzebruchRiemannRoch
#check ComplexGeometry.hirzebruchRiemannRoch_sum
#check ComplexGeometry.noether_formula
#check ComplexGeometry.IsK3Surface.eulerChar_eq_twentyFour
#check ComplexGeometry.IsEnriquesSurface.secondBetti_eq_ten
~~~

If your file also uses names from the core, add `import ComplexGeometry`. The optional import alone exposes only part of it.

For Riemann–Roch alone, use `import ComplexGeometryHRR.NumericalHRR`. This narrower import avoids the surface formulas.

### Inputs and conventions

For [numerical Riemann–Roch](ComplexGeometryHRR/NumericalHRR.lean) supply an $\mathcal O_X$-module `N` and a proof of `HolomorphicModule.HasLocalFrames N r`. The model and manifold live in `Type` and the sheaf in `SheafOfModules.{0}`. The rank `r` is fixed across components. Rank zero and dimension zero are allowed. [Examples](ComplexGeometryHRR/NumericalHRRExamples.lean) also cover additivity in short exact sequences. The [hyperplane line test](Tests/HRR.lean) obtains $2$ on the Riemann sphere by comparing with the curve formula.

See [how to check the rank of a locally free sheaf](../FirstSteps.md#check-the-rank-of-a-locally-free-sheaf) if your input is Mathlib local generator data. In a file that uses only the numerical Riemann–Roch module, also import `ComplexGeometry.Sheaf.Module.Rank.LocalFrameComparison` for `HasLocallyFreeDataOfRank.hasLocalFrames`.

The [characteristic number](ComplexGeometryHRR/SheafCharacteristicNumber.lean) uses the bundle recovered from the local frames. A [comparison](ComplexGeometryHRR/ActualBundleHRR.lean) identifies the coefficient class for a given holomorphic bundle presentation. The proof uses the index of the Dolbeault operator with its formal adjoint.

- The [complex orientation](ComplexGeometryHRR/HolomorphicOrientation.lean) uses [consecutive real and imaginary parts](ComplexGeometryHRR/InterleavedBasis.lean). In dimension two the [comparison with the core](ComplexGeometryHRR/SurfaceOrientationComparison.lean) identifies the fundamental classes and the integral of two first Chern classes with the surface intersection number. On a compact connected curve, [`integral_line_degree`](ComplexGeometryHRR/CurveConvention.lean) shows that the integral of the first Chern class is the degree. It uses the negative of TauCeti's homological orientation, whose fundamental class is [`curveFundamentalClass`](../ComplexGeometry/Topology/Orientation/Curve/CurveFundamentalClass.lean).
- On a complex line the Thom class evaluates to $+1$ on the [positive triangle](vendor/AtiyahSinger/Topology/ComplexOrientationClass.lean) with vertices $-1-i,1,i$. For a line cocycle `L`, [`index_chern_euler` and `index_chern_lift`](ComplexGeometryHRR/LineConvention.lean) compare conventions. The index library's first Chern class is `-L.eulerClass` and, under the stated topological hypotheses, `L.firstChernLift`.

### Start from a Mathlib vector bundle

Suppose `V` is a holomorphic vector bundle with finite-dimensional model fiber `F` on a compact Hausdorff complex manifold. Use its [sheaf of holomorphic sections](../ComplexGeometry/Sheaf/Bundle/Sections.lean) and the local frames from its bundle structure. You can apply the finite sum formula directly.

~~~lean
module
import ComplexGeometryHRR
import ComplexGeometry.Sheaf.Bundle.Sections

open Bundle ComplexGeometry Module
open scoped Manifold ContDiff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [T2Space X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (V : X → Type) [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

example :
    ((∑ q ∈ Finset.range (finrank ℂ E + 1),
      (-1 : ℤ) ^ q * finrank ℂ (moduleCohomology (BundleSections.moduleSheaf E F V) q) : ℤ) : ℚ) =
      chernCharacterToddNumber _ (BundleSections.hasLocalFrames E F V) :=
  hirzebruchRiemannRoch_sum _ (BundleSections.hasLocalFrames E F V)
~~~

The characteristic number on the right uses the sheaf of sections. In degree zero, `BundleSections.cohomologyZero E F V` identifies the cohomology group on the left with the holomorphic sections of `V`.

### The cotangent sheaf

For holomorphic one-forms, the two [descriptions of the cotangent sheaf](../FirstSteps.md#differentiate-a-holomorphic-one-form) give the same characteristic number. Use the isomorphism `HolomorphicForm.oneIso E X` to pass from covectors to alternating forms. Neither the characteristic number nor the Euler characteristic requires a choice of basis.

~~~lean
module
import ComplexGeometryHRR
import ComplexGeometry.Sheaf.HolomorphicForm.LocalFrame

open ComplexGeometry
open scoped Manifold ContDiff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [T2Space X]

example : chernCharacterToddNumber _ (HolomorphicDeRham.hasLocalFrames E X) =
    chernCharacterToddNumber _ (HolomorphicForm.hasLocalFrames_one E X) :=
  chernCharacterToddNumber_eq_of_iso _ (HolomorphicDeRham.hasLocalFrames E X)
    (HolomorphicForm.hasLocalFrames_one E X) ⟨HolomorphicForm.oneIso E X⟩

example : (moduleEulerChar (HolomorphicForm.moduleSheaf E X 1) : ℚ) =
    chernCharacterToddNumber _ (HolomorphicForm.hasLocalFrames_one E X) :=
  hirzebruchRiemannRoch _ (HolomorphicForm.hasLocalFrames_one E X)
~~~

### Noether's formula on a surface

For a compact Hausdorff complex surface `X`, let `d` witness that the complex dimension is two. The [topological Euler characteristic](../ComplexGeometry/Topology/Betti/Euler.lean) is the alternating sum of the Betti numbers. [Noether's formula](ComplexGeometryHRR/NoetherFormula.lean) expresses it in terms of the structure sheaf and the self-intersection of the canonical bundle.

~~~lean
module
import ComplexGeometryHRR

open ComplexGeometry
open scoped Manifold ContDiff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

example [T2Space X] [CompactSpace X] (d : Module.finrank ℂ E = 2) :
    topologicalEulerChar X = 12 * structureEulerChar E X - canonicalSquare X d :=
  eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (noether_formula X d))

example [T2Space X] [CompactSpace X] [ConnectedSpace X] (d : Module.finrank ℂ E = 2) :
    ((bettiNumber X 2).toNat : ℤ) =
      12 * structureEulerChar E X - canonicalSquare X d - 2 + 2 * ((firstBettiNumber X).toNat : ℤ) := by
  have h := noether_formula X d
  rw [surface_eulerChar d] at h
  omega

example (h : IsK3Surface E X) : topologicalEulerChar X = 24 :=
  h.eulerChar_eq_twentyFour

example (h : IsEnriquesSurface E X) : topologicalEulerChar X = 12 :=
  h.eulerChar_eq_twelve
~~~

The first example allows disconnected surfaces. For a connected surface the second example uses $e(X)=2-2b_1(X)+b_2(X)$ to compute the second Betti number. The dimension proof `d` supplies finite dimensionality in both examples. In the last two examples, `h` supplies the surface conditions, including the dimension. If you already have a `TauCeti.FiniteCWType X` instance, use `rw [topologicalEulerChar_eq_eulerChar]` to recover the formula in terms of `TauCeti.eulerChar X`.

### Threefolds

For a compact Hausdorff complex threefold, [`threefold_riemannRoch_sheaf`](ComplexGeometryHRR/Threefold.lean) computes the Euler characteristic of a locally free sheaf of constant rank from Chern numbers. Give `d : Module.finrank ℂ E = 3` for the dimension. Use `tangentChern E X k` for $c_k(T_X)$ and `sheafChern E X N hf k` for the Chern class of a sheaf `N` with local frames `hf`. The [guide](../MainTheorems.md#hirzebruchriemannroch-and-noethers-formula) also states the formulas for line bundles and the twisted tangent sheaf. All four threefold formulas are available via `import ComplexGeometryHRR.Threefold`.

Use [`sheafChern_eq_of_iso`](ComplexGeometryHRR/SheafChernCoordinates.lean) to transfer Chern classes across an isomorphism of locally free sheaves. It suffices to give `Nonempty (N ≅ N')`. For two sets of local frames on the same sheaf `N`, use `⟨CategoryTheory.Iso.refl N⟩`. For the tangent sheaf, `sheafChern_tangent` identifies these classes with `tangentChern E X k` in each degree. To use the isomorphisms `tangentSheafIso` and `twistedTangentIso` to the ANNS sheaves of sections, add `import ComplexGeometryHRR.TangentSheafIso`. Both maps also work on noncompact manifolds.

A compact Hausdorff complex threefold with $c_1(T_X)=0$ in rational cohomology has $\chi(X,\mathcal O_X)=0$. In the [formula for the structure sheaf](ComplexGeometryHRR/Threefold.lean), multiplication takes place in even cohomology and `evenIntegral E X` integrates the top-degree component.

On a compact Hausdorff complex manifold of any dimension $n$, a vanishing top Chern class implies $e(X)=0$. The second example below uses [`topChernNumber_eq_eulerChar`](ComplexGeometryHRR/TopChernNumber.lean) with $n=\dim X$. It also works on disconnected manifolds. The third example combines the same theorem with the Euler characteristic of a K3 surface to compute $\int_X c_2(T_X)=24$.

~~~lean
module
import ComplexGeometryHRR

open ComplexGeometry IndexInterop
open scoped Manifold ContDiff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

example (d : Module.finrank ℂ E = 3) (h : tangentChern E X 1 = 0) :
    structureEulerChar E X = 0 := by
  have hχ := structureEulerChar_threefold E X d
  simpa [h] using hχ

example (h : tangentChern E X (Module.finrank ℂ E) = 0) :
    topologicalEulerChar X = 0 := by
  have hχ := (topChernNumber_eq_eulerChar E X).symm
  simpa [h] using hχ

example (h : IsK3Surface E X) :
    evenIntegral E X (tangentChern E X 2) = 24 := by
  have hχ := topChernNumber_eq_eulerChar E X
  rw [h.1.dimension, h.eulerChar_eq_twentyFour] at hχ
  norm_num at hχ
  exact hχ
~~~

### The top Chern number

[`topChernNumber_eq_eulerChar`](ComplexGeometryHRR/TopChernNumber.lean) states $\int_X c_n(T_X)=e(X)$ on a compact complex manifold of any dimension $n$. The right side is `topologicalEulerChar X`, as in Noether’s formula. The index library and TauCeti orient $\mathbb C^n$ in the same way but choose generators of local homology that differ by a sign [`orientationSign`](ComplexGeometryHRR/OrientationSign.lean). In complex dimension $n\geq 1$ it is `orientationSign (2 * n - 1)`. Its [values](ComplexGeometryHRR/OrientationSignValues.lean) are $-1$ for $n=1$ and $1$ for $n=2$. It is not computed for $n\geq 3$. The Euler classes and the fundamental classes both change by it, so it cancels.

If a calculation uses linear coordinates `e`, rewrite the usual formula with [`evenIntegral_eq_inCoordinates`](ComplexGeometryHRR/IntegralComparison.lean) and [`tangentChern_eq_inCoordinates`](ComplexGeometryHRR/TopChernNumber.lean). The analogous rewrite for a locally free sheaf is [`sheafChern_eq_inCoordinates`](ComplexGeometryHRR/SheafChernCoordinates.lean). To compare two coordinate systems directly, use `evenIntegral_eq_of_coordinates`, `tangentChern_eq_of_coordinates`, or `sheafChern_eq_of_coordinates`.

~~~lean
module
import ComplexGeometryHRR

open ComplexGeometry IndexInterop
open scoped Manifold ContDiff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

example {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) :
    evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e n) =
      (topologicalEulerChar X : ℚ) := by
  rw [← evenIntegral_eq_inCoordinates E X e, ← tangentChern_eq_inCoordinates E X e]
  have d : Module.finrank ℂ E = n := e.toLinearEquiv.finrank_eq.trans (by simp)
  simpa only [d] using topChernNumber_eq_eulerChar E X
~~~

### Chern forms of a connection

For a smooth complex linear connection on a smooth complex vector bundle over a compact Hausdorff manifold, [`deRhamSingular_connectionChernForm`](ComplexGeometryHRR/ChernWeil/ConnectionChernClass.lean) proves $[c_k(\nabla)]=c_k(E)$ for $k\geq 1$. The base can have any finite-dimensional real model. The comparison uses a Mathlib vector bundle with model fiber `EuclideanSpace ℂ (Fin r)`. The [forms and determinant formula](../MainTheorems.md#chern-forms-of-a-connection) allow any finite-dimensional model fiber with a Hermitian inner product.

For a complex vector bundle of rank $r$ over a paracompact Hausdorff space, `integralChernClass r E k` gives the integral Chern class. Both the class and period comparisons now take `cov hc hk` as arguments. To use a specific continuous Hermitian metric `h`, rewrite the result with `integralChernClass_eq_chernClass r E h k`.

The two connections below give the same class. Each side of the equality rewrites to the image of `integralChernClass r E k` in complex cohomology.

~~~lean
module
import ComplexGeometryHRR

open Bundle IndexInterop.ChernWeil
open scoped Bundle ContDiff Manifold

variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M]

variable {r : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin r)

example {E : M → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace V E)]
    [FiberBundle V E]
    [VectorBundle ℂ V E]
    [VectorBundle ℝ V E]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, F)]
    (cov₁ cov₂ : CovariantDerivative 𝓘(ℝ, F) V E)
    [CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative cov₂ ∞]
    (h₁ : IsComplexLinear cov₁) (h₂ : IsComplexLinear cov₂) {k : ℕ} (hk : k ≠ 0) :
    deRhamSingular F M (2 * k) (Submodule.Quotient.mk (connectionChernForm cov₁ h₁ k)) =
    deRhamSingular F M (2 * k) (Submodule.Quotient.mk (connectionChernForm cov₂ h₂ k)) :=
  (deRhamSingular_connectionChernForm cov₁ h₁ hk).trans
    (deRhamSingular_connectionChernForm cov₂ h₂ hk).symm
~~~

For a holomorphic line bundle, [`period_weight_form`](ComplexGeometryHRR/ChernWeil/LineClass.lean) gives the periods of the curvature form of a metric on a compact connected complex manifold, and [`exists_firstChern_iff_mem_hodgePiece`](ComplexGeometryHRR/ChernWeil/ChernType.lean) characterizes the first Chern classes of holomorphic line bundles on a compact connected complex manifold as the integral classes of type $(1,1)$. The norms and the real bundle structure on the fibers of a line bundle are scoped instances, so use `open scoped IndexInterop.ChernWeil`.

### From integral classes to the degree of a line bundle

Write the exponential first Chern class as `L.firstChernLift`. For a connected, locally compact, second-countable Hausdorff base, `index_chern_lift` identifies it with `indexChern L` over $\mathbb Z$. On a compact connected complex manifold, `lineChern_eq_firstChernLift` describes its rational image in degree two. The [curvature formula](ComplexGeometryHRR/ChernWeil/ChernType.lean) represents the complex image of $c_1(L)$ by the curvature form divided by $2\pi$. It assumes that the manifold is connected. A weight `a` describes the metric $e^{u_i}\lvert\cdot\rvert$ in the frame of each domain, and `a.form_apply` gives its curvature $-2i\partial\bar\partial u_i$ there. Every line bundle on a compact Hausdorff manifold has a weight, by `SurfaceAnalysis.Curvature.weight_exists`. The class is independent of the weight `a`. The integral criterion applies to torsion classes as well, even though their complex images vanish.

For a [Mathlib line bundle](../FirstSteps.md#from-a-mathlib-line-bundle-to-its-cohomology) `V`, use `LineCocycle.ofBundle E V` in place of `L`. The example below imports `ComplexGeometry.LineBundle.Section.OfBundle` for this conversion. You can also import the full `ComplexGeometry` package alongside `ComplexGeometryHRR`.

~~~lean
module
import ComplexGeometryHRR
import ComplexGeometry.LineBundle.Section.OfBundle
import ComplexGeometry.Curve.Sphere.LineBundle.Picard

open ComplexGeometry IndexInterop
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]

example {ι : Type*} {L : LineCocycle E X ι} (a : SurfaceAnalysis.Curvature.Weight L) :
    (2 * Real.pi : ℂ)⁻¹ • deRhamClass E X 2 (ChernWeil.complexCurvatureForm a) =
      integralDeRhamClass E L.firstChernLift :=
  ChernWeil.deRhamClass_complexCurvatureForm a

example {ι : Type*} (L : LineCocycle E X ι) : ∃ a : SurfaceAnalysis.Curvature.Weight L,
    (2 * Real.pi : ℂ)⁻¹ • deRhamClass E X 2 (ChernWeil.complexCurvatureForm a) =
      integralDeRhamClass E L.firstChernLift := by
  obtain ⟨a⟩ := SurfaceAnalysis.Curvature.weight_exists (L := L)
  exact ⟨a, ChernWeil.deRhamClass_complexCurvatureForm a⟩

section
open Bundle
variable (V : X → Type) [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

example (a : SurfaceAnalysis.Curvature.Weight (LineCocycle.ofBundle E V)) :
    integralDeRhamClass E (LineCocycle.ofBundle E V).firstChernLift =
      (2 * Real.pi : ℂ)⁻¹ • deRhamClass E X 2 (ChernWeil.complexCurvatureForm a) :=
  (ChernWeil.deRhamClass_complexCurvatureForm a).symm
end

example (a : Singular.IntegralCohomology X 2) :
    (∃ L : LineCocycle E X X, L.firstChernLift = a) ↔
      integralDeRhamClass E a ∈ hodgePiece E X 2 1 1 :=
  IndexInterop.ChernWeil.exists_firstChern_iff_mem_hodgePiece a

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [ConnectedSpace C] [T2Space C]

example {ι : Type*} (L : LineCocycle ℂ C ι) :
    evenIntegral ℂ C (lineChern ℂ C L) = (L.degree : ℚ) :=
  evenIntegral_lineChern L

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

example : evenIntegral ℂ RiemannSphere (lineChern ℂ RiemannSphere hyperplane) = 1 := by
  rw [evenIntegral_lineChern, degree_hyperplane, Int.cast_one]
~~~

The fundamental class used for the degree of a curve is `curveFundamentalClass`. The [orientation conventions](../Conventions.md) explain why the integral of the hyperplane class on the Riemann sphere is positive.

### The index theorem alone

~~~lean
import AtiyahSinger.Analysis.BaseCohomologicalIndexTheorem

#check AtiyahSinger.DifferentialOperator.index_eq_base_characteristic_number
#check AtiyahSinger.AtlasPseudodifferentialOperator.index_eq_base_characteristic_number
~~~

The [differential operator theorem](vendor/AtiyahSinger/Analysis/BaseCohomologicalIndexTheorem.lean) identifies the analytic index of an elliptic differential operator with a rational characteristic number on the base. It uses the operator's principal symbol. The hypotheses include a compact smooth manifold without boundary, a homological orientation, smooth complex bundles, a smooth tangent metric, a continuous Hermitian metric on the complexified tangent bundle, a smooth positive measure and a quantization presentation. The orientation is used both in fiber integration and in the integral on the base. The sign is $(-1)^{n(n+1)/2}$ in real dimension $n$. The [four-dimensional example](Tests/Index.lean) specializes the formula and checks the positive sign.

The atlas theorem takes a smooth homogeneous representative of the principal symbol off zero, an identification with the principal symbol class and a proof of ellipticity. The [exterior Thom class](vendor/AtiyahSinger/Topology/ExteriorParityThomClass.lean) is also available.

## Check the package

From the repository root, with Python 3.11 or later, run

~~~sh
python3 -I hrr/check.py --cache
~~~

Only Mathlib has a downloadable cache in this command. The initial index build can take several hours. A subsequent `python3 -I hrr/check.py` reuses Lake's local build. The script groups the larger targets to keep independent, memory-intensive proofs apart. It defaults to three Lake workers. The library sets one Lean thread per module to control peak memory. Set `LEAN_NUM_THREADS=1` before the command to build one module at a time.

The script checks the inherited pins and source inventory, then runs the [index](Tests/Index.lean) and [combined](Tests/HRR.lean) axiom checks. They match the loaded modules against the sources and check each declaration's transitive axioms against `propext`, `Classical.choice` and `Quot.sound`. In `hrr/`, plain `lake build` targets the index alone. Use `lake build ComplexGeometryHRR` for the Riemann–Roch entry point.

[CI](../.github/workflows/check.yml) checks both packages on code changes. It first tries the restored index when time permits. If the index needs rebuilding, three jobs share the work and the last job checks both libraries against the current core.

See [source, license and reproduction instructions](../vendor/README.md#the-global-index-theorem) for the exact upstream revision and local changes.

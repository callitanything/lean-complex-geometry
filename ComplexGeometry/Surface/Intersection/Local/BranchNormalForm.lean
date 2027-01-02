module

import ComplexGeometry.Surface.Intersection.Local.SliceExpansion
import ComplexGeometry.Manifold.Product.ProductDifferential
import ComplexGeometry.Manifold.Product.SumDifferential
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential

/-!
# Coordinates for two or three local branches

The unit factor of a finite-order one-variable analytic germ can be absorbed
in a transverse coordinate without choosing a root of that unit.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] {x : X} {z w A t : X → ℂ} {u : ℂ → ℂ}

/-- A unit factor in the last branch can be absorbed into the second coordinate. -/
theorem exists_power_branch_coordinates (e : E ≃L[ℂ] ℂ × ℂ) (n : ℕ)
    (hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x) (hz0 : z x = 0)
    (hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x) (hw0 : w x = 0)
    (hi : Injective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ w x)))
    (hA : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x) (hA0 : A x ≠ 0)
    (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u 0) (hu0 : u 0 ≠ 0)
    (ht : ∀ᶠ y in 𝓝 x, t y = (z y)^n * u (z y) + A y * w y) :
    ∃ q : X → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧ q x = 0 ∧
      (∀ᶠ y in 𝓝 x, w y = 0 ↔ (q y).2 = 0) ∧
      (∀ᶠ y in 𝓝 x, z y = 0 ↔ (q y).1 = 0) ∧
      ∀ᶠ y in 𝓝 x, t y = 0 ↔ (q y).2 = (q y).1 ^ n := by
  let c : X → ℂ := fun y ↦ -A y / u (z y)
  have hu' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ u (z y)) x := by
    have huz : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u (z x) := by simpa [hz0] using hu
    exact huz.comp x hz
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ c x :=
    hA.neg.div₀ hu' (by simpa [hz0] using hu0)
  have hc0 : c x ≠ 0 := by
    simp [c,hz0,hA0,hu0]
  have hη : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (w * c) x := hw.mul hc
  have hηdiff (v : E) : modelDifferential E ℂ (w * c) x v =
      c x * modelDifferential E ℂ w x v := by
    rw [modelDifferential_mul hw hc,hw0,zero_mul,zero_add]
  have hinj : Injective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ (w * c) x)) := by
    intro a b hab
    apply hi
    apply Prod.ext
    · have hfirst := congrArg (fun q : ℂ × ℂ ↦ q.1) hab
      exact hfirst
    · have he := congrArg Prod.snd hab
      change modelDifferential E ℂ (w * c) x a = modelDifferential E ℂ (w * c) x b at he
      rw [hηdiff,hηdiff] at he
      exact mul_left_cancel₀ hc0 he
  let q (y : X) := (z y,(w * c) y)
  have hq := isLocalDiffeomorphAt_of_injective_pair e hz hη hinj
  refine ⟨q,hq,?_,?_,?_,?_⟩
  · exact Prod.ext hz0 (by simp [q,hw0])
  · have hcn : ∀ᶠ y in 𝓝 x, c y ≠ 0 := hc.continuousAt.eventually_ne hc0
    filter_upwards [hcn] with y hy
    change w y = 0 ↔ w y * c y = 0
    exact ⟨fun h ↦ by simp [h], fun h ↦ (mul_eq_zero.mp h).resolve_right hy⟩
  · exact Filter.Eventually.of_forall (fun _ ↦ Iff.rfl)
  · have hun : ∀ᶠ y in 𝓝 x, u (z y) ≠ 0 :=
      hu'.continuousAt.eventually_ne (by simpa [hz0] using hu0)
    filter_upwards [hun,ht] with y hy ht'
    change t y = 0 ↔ w y * (-A y / u (z y)) = (z y)^n
    rw [ht']
    have he : w y * (-A y / u (z y)) = -(A y * w y) / u (z y) := by ring
    rw [he,div_eq_iff hy]
    constructor <;> intro h <;> linear_combination -h

/-- A finite-order branch expansion has simultaneous local coordinates for
the first axis, the transverse axis and the last branch. -/
theorem exists_branch_coordinates_of_order (e : E ≃L[ℂ] ℂ × ℂ) (n : ℕ)
    (hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x) (hz0 : z x = 0)
    (hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x) (hw0 : w x = 0)
    (hi : Injective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ w x)))
    (hA : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x) (hA0 : A x ≠ 0)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (horder : analyticOrderAt g 0 = n)
    (ht : ∀ᶠ y in 𝓝 x, t y = g (z y) + A y * w y) :
    ∃ q : X → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧ q x = 0 ∧
      (∀ᶠ y in 𝓝 x, w y = 0 ↔ (q y).2 = 0) ∧
      (∀ᶠ y in 𝓝 x, z y = 0 ↔ (q y).1 = 0) ∧
      ∀ᶠ y in 𝓝 x, t y = 0 ↔ (q y).2 = (q y).1 ^ n := by
  obtain ⟨u,hu,hu0,hfactor⟩ := hg.analyticOrderAt_eq_natCast.mp horder
  have hu' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u 0 := contMDiffAt_iff_contDiffAt.mpr hu.contDiffAt
  have hfactor' : ∀ᶠ a in 𝓝 (0 : ℂ), g a = a ^ n * u a := by
    filter_upwards [hfactor] with a ha
    simpa using ha
  have he : ∀ᶠ y in 𝓝 x, t y = (z y) ^ n * u (z y) + A y * w y := by
    have hzn : Tendsto z (𝓝 x) (𝓝 (0 : ℂ)) := by simpa [hz0] using hz.continuousAt.tendsto
    filter_upwards [ht,hzn.eventually hfactor'] with y ht' hg'
    rw [ht',hg']
  exact exists_power_branch_coordinates e n hz hz0 hw hw0 hi hA hA0 hu' hu0 he

variable {g : ℂ → ℂ}

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The third branch is transverse to the first coordinate axis only if the
coefficient of the second coordinate is nonzero. -/
theorem coefficient_ne_zero_of_transverse (e : E ≃L[ℂ] ℂ × ℂ)
    (hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x)
    (hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x) (hw0 : w x = 0)
    (hi : Injective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ w x)))
    (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g (z x))
    (hA : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x)
    (he : t =ᶠ[𝓝 x] (g ∘ z) + A * w)
    (htrans : Injective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ t x))) :
    A x ≠ 0 := by
  have hsurj : Surjective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ w x)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.toLinearEquiv.finrank_eq).mp hi
  obtain ⟨v,hv⟩ := hsurj (0,1)
  have hzv : modelDifferential E ℂ z x v = 0 := congrArg Prod.fst hv
  have hwv : modelDifferential E ℂ w x v = 1 := congrArg Prod.snd hv
  have hvne : v ≠ 0 := by
    intro heq
    subst v
    simp at hwv
  have htne : modelDifferential E ℂ t x v ≠ 0 := by
    intro htv
    apply hvne
    apply htrans
    apply Prod.ext <;> simp [hzv,htv]
  have hgz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ z) x := hg.comp x hz
  have hgzv : modelDifferential E ℂ (g ∘ z) x v = 0 := by
    change mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (g ∘ z) x v = 0
    rw [mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hz.mdifferentiableAt (by simp))]
    change mfderiv 𝓘(ℂ) 𝓘(ℂ) g (z x) (modelDifferential E ℂ z x v) = 0
    rw [hzv]
    exact map_zero _
  have heq : modelDifferential E ℂ t x v = modelDifferential E ℂ ((g ∘ z) + A * w) x v :=
    DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
  rw [modelDifferential_add hgz (hA.mul hw),modelDifferential_mul hA hw,hgzv,hw0,hwv] at heq
  simp only [mul_one,zero_mul,add_zero,zero_add] at heq
  exact heq ▸ htne

variable {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {r : K.sections} {S : Set X}

/-- A transverse auxiliary axis gives a simultaneous normal form, with the
exponent equal to the local intersection length. -/
theorem exists_section_branch_coordinates (e : E ≃L[ℂ] ℂ × ℂ)
    (hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x) (hz0 : z x = 0)
    (hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x) (hw0 : w x = 0)
    (hi : Injective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ w x)))
    (haxis : ∀ᶠ y in 𝓝 x, w y = 0 ↔ s.val y = 0)
    (hs : LineCocycle.IsDefiningSection s S) (hr : r.val x = 0)
    (hisol : LineCocycle.IsolatedCommonZeroAt s r x)
    (htrans : Injective ((modelDifferential E ℂ z x).prod (LineCocycle.sectionDifferential r x))) :
    ∃ q : X → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧ q x = 0 ∧
      (∀ᶠ y in 𝓝 x, s.val y = 0 ↔ (q y).2 = 0) ∧
      (∀ᶠ y in 𝓝 x, z y = 0 ↔ (q y).1 = 0) ∧
      ∀ᶠ y in 𝓝 x, r.val y = 0 ↔ (q y).2 = (q y).1 ^ LineCocycle.localIntersection s r x := by
  obtain ⟨g,A,hg,hg0,horder,hA,hexp⟩ :=
    LineCocycle.exists_slice_expansion e hz hz0 hw hw0 hi haxis hs hr hisol
  have hgM : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g (z x) := by
    rw [hz0]
    exact contMDiffAt_iff_contDiffAt.mpr hg.contDiffAt
  have hexp' : K.coeff r.val (K.indexAt x) =ᶠ[𝓝 x] (g ∘ z) + A * w := hexp
  have hA0 : A x ≠ 0 := coefficient_ne_zero_of_transverse e hz hw hw0 hi hgM hA hexp' htrans
  obtain ⟨q,hq,hq0,hqw,hqz,hqr⟩ := exists_branch_coordinates_of_order e
    (LineCocycle.localIntersection s r x) hz hz0 hw hw0 hi hA hA0 hg horder hexp
  refine ⟨q,hq,hq0,?_,hqz,?_⟩
  · filter_upwards [haxis,hqw] with y ha hwq
    exact ha.symm.trans hwq
  · filter_upwards [hqr,(K.domain (K.indexAt x)).isOpen.mem_nhds (K.mem_domain x)] with y hq' hy
    exact (K.coeff_eq_zero_iff r.val hy).symm.trans hq'

end ComplexGeometry

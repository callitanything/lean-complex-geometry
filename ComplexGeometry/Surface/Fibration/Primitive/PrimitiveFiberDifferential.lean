module

import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveFiberEquation
import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceParameterChange
import ComplexGeometry.Surface.Fibration.VerticalField.PowerDifferential
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# A differential criterion separating the geometric and residual multiplicities
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)

/-- At a point of a fiber, regularity of the map requires both unit
geometric multiplicity and a simple primitive equation there. -/
theorem surjective_mfderiv_iff_primitiveFiber {x : X} {b : B} (hx : p x = b) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) ↔ fiberMultiplicity hp hs b = 1 ∧
      Surjective (sectionDifferential (primitiveFiberSection hp hs b) x) := by
  subst b
  let b := p x
  let L := primitiveFiberLine hp hs b
  let v := L.coeff (primitiveFiberSection hp hs b).val (L.indexAt x)
  have hv : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ v x :=
    L.mem_sections_iff_at_index.mp (primitiveFiberSection hp hs b).property x
  have hvx : v x = 0 := (L.coeff_indexAt _ x).trans
    ((primitiveFiberSection_zero_iff hp hs b x).mpr rfl)
  obtain ⟨a,ha,ha₀,ht⟩ := exists_unit_primitiveFiberEquation hp hs (x := x) (b := b) rfl
  let n := fiberMultiplicity hp hs b - 1
  have hn : n + 1 = fiberMultiplicity hp hs b := Nat.sub_add_cancel (fiberMultiplicity_pos hp hs b)
  have ht' : curveParameter b ∘ p =ᶠ[𝓝 x] fun y ↦ a y * v y ^ (n+1) := by rw [hn]; exact ht
  have he : modelDifferential E ℂ p x =
      ((v x ^ n) * (((n : ℂ) + 1) * a x)) • modelDifferential E ℂ v x := by
    have hy := (contMDiffAt_curveParameter b).mdifferentiableAt (by simp)
    have hd := mfderiv_comp x hy (hp.mdifferentiableAt (by simp))
    ext w
    have hc : modelDifferential E ℂ (curveParameter b ∘ p) x w =
        modelDifferential ℂ ℂ (curveParameter b) b (modelDifferential E ℂ p x w) :=
      DFunLike.congr_fun hd w
    rw [modelDifferential_curveParameter_at (mem_chart_source ℂ b),
      transition_self (mem_chart_source ℂ b),one_mul] at hc
    rw [← hc,LinearMap.smul_apply,smul_eq_mul]
    refine (DFunLike.congr_fun (ht'.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) w).trans ?_
    refine (modelDifferential_mul_pow_succ ha hv n w).trans ?_
    rw [hvx,zero_mul,add_zero,← mul_assoc]
  change Surjective (modelDifferential E ℂ p x) ↔ fiberMultiplicity hp hs b = 1 ∧
    Surjective (modelDifferential E ℂ v x)
  rw [he,← hn,LinearMap.surjective_iff_ne_zero,LinearMap.surjective_iff_ne_zero]
  by_cases hn₀ : n = 0
  · simp [hn₀,ha₀]
  · simp [hvx,zero_pow hn₀,hn₀]

theorem regularValue_iff_primitiveFiber (b : B) :
    (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ↔
      fiberMultiplicity hp hs b = 1 ∧
      IsDefiningSection (primitiveFiberSection hp hs b) (p ⁻¹' {b}) := by
  constructor
  · intro hd
    obtain ⟨x,hx⟩ := hs b
    refine ⟨((surjective_mfderiv_iff_primitiveFiber hp hs hx).mp (hd x hx)).1,
      primitiveFiberSection_zero_iff hp hs b,?_⟩
    intro y hy
    have he := (primitiveFiberSection_zero_iff hp hs b y).mp hy
    exact ((surjective_mfderiv_iff_primitiveFiber hp hs he).mp (hd y he)).2
  · rintro ⟨hm,hv⟩ x hx
    exact (surjective_mfderiv_iff_primitiveFiber hp hs hx).mpr
      ⟨hm,hv.transverse x ((primitiveFiberSection_zero_iff hp hs b x).mpr hx)⟩

end ComplexGeometry

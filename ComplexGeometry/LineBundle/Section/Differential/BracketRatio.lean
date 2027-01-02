module

public import ComplexGeometry.LineBundle.Section.Differential.Bracket
import ComplexGeometry.LineBundle.Section.Ratio
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Manifold.OneForm.Holomorphic.LocallyConstant
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.Product.ProductDifferential

/-!
# Proportionality from a vanishing alternating differential
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}

variable (s t : L.sections) {x : X}

theorem sectionBracket_ratio (hs : s.val x ≠ 0) (v : E) :
    sectionBracket s t x v =
      s.val x ^ 2 * mvfderiv 𝓘(ℂ,E) (fun z ↦ t.val z / s.val z) x v := by
  let q := fun z ↦ t.val z / s.val z
  let i := L.indexAt x
  have hq := L.contMDiffAt_div t s hs
  have he : L.coeff t.val i =ᶠ[𝓝 x] q * L.coeff s.val i := by
    filter_upwards [(isOpen_nonzero s).mem_nhds hs] with y hy
    have h : s.val y ≠ 0 := hy
    simp only [q,coeff,Pi.mul_apply]
    field_simp
  have hd : modelDifferential E ℂ (L.coeff t.val i) x v =
      modelDifferential E ℂ (q * L.coeff s.val i) x v :=
    DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
  rw [modelDifferential_mul hq (L.mem_sections_iff_at_index.mp s.property x)] at hd
  change s.val x * modelDifferential E ℂ (L.coeff t.val i) x v -
    t.val x * modelDifferential E ℂ (L.coeff s.val i) x v =
      s.val x ^ 2 * modelDifferential E ℂ q x v
  rw [hd]
  unfold i q
  rw [coeff_indexAt]
  field_simp
  ring

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]

theorem eq_smul_of_sectionBracket_zero (hs : s.val x ≠ 0)
    (h : ∀ y, sectionBracket s t y = 0) :
    t = (t.val x / s.val x) • s := by
  have he : ∀ᶠ y in 𝓝 x, t.val y / s.val y = t.val x / s.val x := by
    apply eventually_eq_of_mvfderiv_zero (E := E)
    filter_upwards [(isOpen_nonzero s).mem_nhds hs] with y hy
    refine ⟨L.contMDiffAt_div t s hy,?_⟩
    ext v
    have hz := sectionBracket_ratio s t hy v
    rw [h y] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero 2 hy)
  apply sub_eq_zero.mp
  apply eq_zero_of_eventuallyEq (x := x)
  filter_upwards [he,(isOpen_nonzero s).mem_nhds hs] with y hy hsy
  exact sub_eq_zero.mpr ((div_eq_iff hsy).mp hy)

end ComplexGeometry.LineCocycle

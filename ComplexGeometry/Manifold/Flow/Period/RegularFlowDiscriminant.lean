module

import ComplexGeometry.Manifold.Flow.Period.LocalPeriodPair
import ComplexGeometry.Curve.Uniformization.CurveLatticeSum
import ComplexGeometry.Analysis.Lattice.Weierstrass.LatticeDiscriminant
public import ComplexGeometry.Fibration.Period.Discriminant.Polynomial
public import ComplexGeometry.Manifold.Flow.Global.TimePeriods
import ComplexGeometry.Fibration.RegularFiber.Basic

/-!
# A nowhere vanishing discriminant on the regular family
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEntireFiberFlow

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} {V : X → E} {F : ℂ → X → X} {U : Set B}
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hF : IsEntireFiberFlow p V U F)
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hn : ∀ x, p x ∈ U → V x ≠ 0) (hc : ∀ c ∈ U, IsPreconnected (p ⁻¹' {c}))

include e hp hF hd hn hc

theorem mem_timePeriods_iff_return {x : X} (hx : p x ∈ U) (t : ℂ) :
    t ∈ timePeriods p F (p x) ↔ F t x = x :=
  hF.mem_timePeriods_iff hx (regularFiberAtlas e hp (p x) (fun y hy ↦ hd y (hy ▸ hx)))
    (fun y hy ↦ hn y (hy ▸ hx)) (hc _ hx) rfl

theorem regular_discriminant [T2Space X] (ho : IsOpen U) (hpr : IsProperMap p)
    {b : B} (hb : b ∈ U) (hs : b ∈ range p) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞
      (fun c ↦ periodDiscriminant (latticeSum (timePeriods p F c) 4)
        (latticeSum (timePeriods p F c) 6)) b ∧
      periodDiscriminant (latticeSum (timePeriods p F b) 4) (latticeSum (timePeriods p F b) 6) ≠ 0 := by
  obtain ⟨u,v,h⟩ := hF.exists_local_periodPair e hp ho hb hd hn hc hpr hs
  have h₄ := contMDiffAt_latticeSum (k := 4) (by decide) h
  have h₆ := contMDiffAt_latticeSum (k := 6) (by decide) h
  refine ⟨((contMDiffAt_const.mul h₄).pow 3).sub
    (contMDiffAt_const.mul ((contMDiffAt_const.mul h₆).pow 2)),?_⟩
  let P : PeriodPair := ⟨u b,v b,h.self_of_nhds.2.2.1⟩
  rw [show timePeriods p F b = P.lattice from h.self_of_nhds.2.2.2]
  exact periodDiscriminant_ne_zero _

end ComplexGeometry.IsEntireFiberFlow

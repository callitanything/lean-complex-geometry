module

import ComplexGeometry.Surface.Resolution.Multiplicity.PersistentSlope
public import ComplexGeometry.Surface.Resolution.Multiplicity.SurfaceContact
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
import ComplexGeometry.Analysis.PlaneCurve.VerticalContact
import ComplexGeometry.Surface.Blowup.Chart.AdaptedBlowup
import ComplexGeometry.Surface.Resolution.Equation.AdaptedEquation
import ComplexGeometry.Surface.Resolution.Multiplicity.PlaneMultiplicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify

/-!
# Drop of contact at a point of persistent multiplicity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

variable {m k : ℕ} {p : PointBlowup e a}

/-- If multiplicity does not drop, transport the given plane equation
and the chosen derivative. The new contact order is strictly smaller. -/
theorem exists_lt_contactOrderAt (hm : L.multiplicityAt s a = ↑(m+1 : ℕ))
    (hk : HasContactOrderAt s a m k) (hp : blowdown e a p = a)
    (hi : ↑(m+1 : ℕ) ≤ (strictTransformLine e a s).multiplicityAt
      (strictTransform e a s hs) p) :
    ∃ l < k, HasContactOrderAt (strictTransform e a s hs) p m l := by
  obtain ⟨φ,F,j,h0,hφ,hf,hj,hk⟩ := hk
  obtain ⟨c,b,ψ,hc,hb,hψ,he⟩ := exists_adapted_chart e a hφ.chart h0 hp
  obtain ⟨G,hg,hu⟩ := exists_planeEquation_strictTransform e a s hs hφ h0 hψ he
  rw [hm,ENat.toNat_natCast] at hu
  have hz : G (0,b) = 0 := by
    rw [hg.zero_iff,hb,← multiplicityAt_pos]
    exact lt_of_lt_of_le (by simp) hi
  have hv := hi.trans (by rw [← hb]; exact hg.multiplicityAt_le :
    _ ≤ verticalOrder G (0,b))
  obtain ⟨rfl,rfl⟩ := persistent_slope hc hf hg.analytic hz hv hu
  have ht : IsPlaneTransformAt F G (m+1) 0 := ⟨hg.analytic,hu⟩
  obtain ⟨l,hl,ho⟩ := ht.exists_lt_contact hf.analytic (by omega) hk
  exact ⟨l,hl,ψ,G,j,hb,hg,ht.isVerticallyCentered hf hv,hj,ho⟩

theorem smoothSupportAt_strictTransform_of_ne (hp : blowdown e a p ≠ a)
    (h : HasSmoothSupportAt s (blowdown e a p)) :
    HasSmoothSupportAt (strictTransform e a s hs) p := by
  apply h.comap (isLocalDiffeomorphAt_blowdown e a hp)
  filter_upwards [(continuous_blowdown e a).continuousAt.eventually_ne hp] with q hq
  exact strictTransform_eq_zero_iff e a s hs hq

end PointBlowup

end ComplexGeometry

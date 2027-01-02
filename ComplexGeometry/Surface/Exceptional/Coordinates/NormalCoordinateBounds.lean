module

import ComplexGeometry.Surface.Exceptional.Coordinates.NormalCoordinateChange
import ComplexGeometry.Analysis.Gluing.Majorant.CompactExpansion
public import ComplexGeometry.Surface.Exceptional.Coordinates.NormalCoordinates

/-!
# Uniform Taylor bounds for changes of ambient coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : RiemannSphere → X} {a x : RiemannSphere} {z : ℂ}
variable [FiniteDimensional ℂ E] {P : NormalProjection E i (hyperplane.power (-1))}

open ProjectiveGrowth

namespace Atlas

variable (T : Atlas P) {p q r : ↥T.centers}

open SeriesMajorant

theorem exists_pair_bound (C : IsEmbeddedRationalCurve E i) (p q : ↥T.centers) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ z ∈ T.affineCover.U p, z ∈ T.affineCover.U q →
      ∃ f : FormalMultilinearSeries ℂ E E, HasFPowerSeriesAt (T.change p q z) f 0 ∧
        ∀ n, 0 < n → ‖f n‖ ≤ D * D ^ n := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let K := closure (T.patch p) ∩ closure (T.patch q)
  have hk : IsCompact K := (isClosed_closure.inter isClosed_closure).isCompact
  have hc : ContinuousOn (T.center q) K := fun _ hx ↦
    (T.regular_center C hx.2).continuousAt.continuousWithinAt
  have ht : AnalyticOnNhd ℂ (T.transition p q) (T.center q '' K) := by
    rintro _ ⟨x,hx,rfl⟩
    exact T.analytic_transition hx.1 hx.2
  obtain ⟨D,hD,hb⟩ := compact_offset_expansion (hk.image_of_continuousOn hc) ht
  refine ⟨D,hD,fun z hp hq ↦ ?_⟩
  have hm : T.node q z ∈ T.center q '' K :=
    ⟨↑z,⟨subset_closure hp,subset_closure hq⟩,rfl⟩
  obtain ⟨f,hf,hf'⟩ := hb _ hm
  rw [T.transition_node p hq] at hf
  exact ⟨f,hf,hf'⟩

/-- Positive-order bounds also control the linearized change. -/
structure Expansions where
  scale : ℝ
  pos : 1 ≤ scale
  series : ↥T.centers → ↥T.centers → ℂ → FormalMultilinearSeries ℂ E E
  valid : ∀ {p q z}, z ∈ T.affineCover.U p → z ∈ T.affineCover.U q →
    HasFPowerSeriesAt (T.change p q z) (series p q z) 0
  bound : ∀ {p q z}, z ∈ T.affineCover.U p → z ∈ T.affineCover.U q →
    ∀ n, 0 < n → ‖series p q z n‖ ≤ scale * scale ^ n

theorem exists_expansions (C : IsEmbeddedRationalCurve E i) : Nonempty T.Expansions := by
  classical
  choose D hD hd using T.exists_pair_bound C
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (uncurry D)
  let f (p q : ↥T.centers) (z : ℂ) :=
    if h : z ∈ T.affineCover.U p ∧ z ∈ T.affineCover.U q then (hd p q z h.1 h.2).choose else 0
  refine ⟨⟨max 1 B,le_max_left _ _,f,?_,?_⟩⟩
  · intro p q z hp hq
    rw [show f p q z = _ from dite_eq_left (And.intro hp hq)]
    exact (hd p q z hp hq).choose_spec.1
  · intro p q z hp hq n hn
    have he : D p q ≤ max 1 B := (hB (mem_range_self (p,q))).trans (le_max_right _ _)
    have hx := zero_le_one.trans (hD p q)
    rw [show f p q z = _ from dite_eq_left (And.intro hp hq)]
    exact ((hd p q z hp hq).choose_spec.2 n hn).trans
      (mul_le_mul he (pow_le_pow_left₀ hx he n) (pow_nonneg hx _) (hx.trans he))

variable {T}

theorem Expansions.norm_move (H : T.Expansions) (hp : z ∈ T.affineCover.U p)
    (hq : z ∈ T.affineCover.U q) (v : E) :
    ‖T.move p q z v‖ ≤ (H.scale * H.scale) * ‖v‖ := by
  rw [← T.derivative_change p q z v,(H.valid hp hq).fderiv_eq]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa using H.bound hp hq 1 one_pos

end Atlas

end ExceptionalNeighborhood

end ComplexGeometry

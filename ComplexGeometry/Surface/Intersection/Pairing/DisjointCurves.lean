module

import ComplexGeometry.Surface.Exceptional.ExceptionalPairing
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.SurfacePairing
import ComplexGeometry.Surface.Intersection.Pairing.CurvePairing
import ComplexGeometry.Surface.Intersection.Pairing.IntersectionDivisor

/-!
# Disjoint curves with nonzero self-intersection
-/

public section

open Module Function Set TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] (h : finrank ℂ E = 2)

theorem linearIndependent_of_orthogonal {R A I : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup A] [Module R A] (B : LinearMap.BilinForm R A) {v : I → A}
    (ho : ∀ i j, i ≠ j → B (v i) (v j) = 0) (hn : ∀ i, B (v i) (v i) ≠ 0) :
    LinearIndependent R v := by
  rw [linearIndependent_iff']
  intro s g he i hi
  have hv := congrArg (B (v i)) he
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi, map_smul, smul_eq_mul] at hv
  · exact (mul_eq_zero.mp hv).resolve_right (hn i)
  · intro j _ hj
    rw [map_smul, ho i j (Ne.symm hj), smul_zero]

theorem surfacePairing_eq_zero_of_disjoint
    {B D : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [ConnectedSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [TopologicalSpace D] [T2Space D] [CompactSpace D] [ConnectedSpace D]
    [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] {i : B → X} {j : D → X}
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
    (hd : ∀ b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
    (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hdis : Disjoint (range i) (range j)) :
    surfacePairing X h (curveClass hi) (curveClass hj) = 0 := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,h])
  have C := isSmoothHypersurface_of_closedEmbedding e hi
    (hi.continuous.isClosedEmbedding he.injective) hd
  have hn : ¬ range j ⊆ range i := by
    obtain ⟨x,hx⟩ := range_nonempty j
    exact fun h ↦ disjoint_left.mp hdis (h hx) hx
  rw [← C.intersectionWith_eq_surfacePairing h hi he hd hj]
  exact (C.intersectionWith_eq_zero_iff hj hn).mpr hdis

variable {I : Type*}

/-- A bound on a family with arbitrary parameter curves. -/
theorem card_le_bettiNumber_of_disjoint_curves
    {B : I → Type} [∀ a, TopologicalSpace (B a)] [∀ a, T2Space (B a)] [∀ a, CompactSpace (B a)]
    [∀ a, ConnectedSpace (B a)] [∀ a, ChartedSpace ℂ (B a)] [∀ a, IsManifold 𝓘(ℂ) ∞ (B a)]
    {i : ∀ a, B a → X} (hi : ∀ a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (i a))
    (he : ∀ a, Topology.IsEmbedding (i a))
    (hd : ∀ a b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) (i a) b))
    (hdis : Pairwise fun a b ↦ Disjoint (range (i a)) (range (i b)))
    (hn : ∀ a, surfacePairing X h (curveClass (hi a)) (curveClass (hi a)) ≠ 0) :
    Finite I ∧ Nat.card I ≤ (bettiNumber X 2).toNat := by
  let := finite_integralHomology_complex (E := E) (X := X) 2
  have hl : LinearIndependent ℤ (fun a ↦ curveClass (hi a)) :=
    linearIndependent_of_orthogonal (surfacePairing X h)
      (fun a b hab ↦ surfacePairing_eq_zero_of_disjoint h (hi a) (he a) (hd a) (hi b) (hdis hab)) hn
  let := hl.finite
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, bettiNumber_toNat]
  exact ⟨hl.finite,hl.fintype_card_le_finrank⟩

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

include h in
theorem card_le_bettiNumber_of_disjoint_exceptional
    {i : I → RiemannSphere → X} (C : ∀ a, IsExceptionalCurveOfFirstKind E (i a))
    (hdis : Pairwise fun a b ↦ Disjoint (range (i a)) (range (i b))) :
    Finite I ∧ Nat.card I ≤ (bettiNumber X 2).toNat :=
  card_le_bettiNumber_of_disjoint_curves h (i := i) (fun a ↦ (C a).holomorphic)
    (fun a ↦ (C a).embedding) (fun a ↦ (C a).immersion) hdis
    (fun a ↦ by rw [(C a).square_eq_neg_one h]; norm_num)

end ComplexGeometry

module

public import ComplexGeometry.Divisor.Multiplicity.CurveOrderSum
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Fibration.Connected.GeneralFibres

/-!
# Counting distinct points to bound the degree on a normalized curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B] {ι : Type*} {L : LineCocycle ℂ B ι}
  {s : L.sections}

theorem LineCocycle.card_le_degree_of_distinct_zeros (hs : s ≠ 0) {n : ℕ}
    {x : Fin n → B} (hi : Injective x) (hz : ∀ j, s.val (x j) = 0) :
    (n : ℤ) ≤ L.degree := by
  classical
  let T := Finset.univ.image x
  have ht : T.card = n := by rw [Finset.card_image_of_injective _ hi]; simp
  have he := CurveDivisor.sum_coeff_le_degree (L.zeroDivisor_nonneg hs) T
  rw [degree_zeroDivisor hs] at he
  have h1 : ∑ y ∈ T, (1 : ℤ) = n := by simp [ht]
  refine h1.ge.trans ((Finset.sum_le_sum ?_).trans he)
  intro y hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  have hn : (L.zeroDivisor s hs) (x j) ≠ 0 :=
    show x j ∈ Function.support (L.zeroDivisor s hs) by rw [L.support_zeroDivisor hs]; exact hz j
  exact Int.add_one_le_of_lt (lt_of_le_of_ne (L.zeroDivisor_nonneg hs (x j)) hn.symm)

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] {S : Set X} {i : B → X} (h : IsCurveNormalization E S i)
  {K : LineCocycle E X ι} {t : K.sections}

/-- Each distinct point of the intersection contributes at least one,
even if the curve is singular at that point. -/
theorem IsCurveNormalization.card_le_degreeOnCurve
    (hf : (S ∩ {x | t.val x = 0}).Finite) {n : ℕ} {x : Fin n → X}
    (hi : Injective x) (hz : ∀ j, x j ∈ S ∧ t.val (x j) = 0) :
    (n : ℤ) ≤ K.degreeOnCurve h.holomorphic := by
  have hn : K.pullbackSections h.holomorphic t ≠ 0 := by
    intro ht
    have := infinite_curve B
    apply (Set.infinite_univ (α := B))
    apply (h.preimage_finite hf).subset
    intro b _
    exact ⟨h.mem b,congrArg (fun a : (K.pullback h.holomorphic).sections ↦ a.val b) ht⟩
  choose y hy using fun j ↦ h.exists_point (hz j).1
  have inj : Injective y := fun j k he ↦ hi ((hy j).symm.trans ((congrArg i he).trans (hy k)))
  apply card_le_degree_of_distinct_zeros hn inj
  intro j
  rw [pullbackSections_apply, hy j]
  exact (hz j).2

end ComplexGeometry

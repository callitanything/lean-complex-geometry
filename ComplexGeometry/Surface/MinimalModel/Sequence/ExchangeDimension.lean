module

import ComplexGeometry.Surface.Exceptional.DisjointDimension
import ComplexGeometry.Surface.MinimalModel.Meromorphic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Contraction.Manifold
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Blowup.Canonical.Modification
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
import ComplexGeometry.Surface.MinimalModel.Sequence.CommutingContractions
import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Exchanging first blowdowns in algebraic dimension at most one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped RiemannSphere

variable {E X Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]
  [FiniteDimensional ℂ E] [hK : CompactSpace X] [hX : ConnectedSpace X]
  {p : X → Y} {q : X → Z}

theorem IsPointBlowdown.same_or_commute_of_algebraicDimension_le_one
    (hp : IsPointBlowdown E p) (hq : IsPointBlowdown E q)
    (e : E ≃L[ℂ] ℂ × ℂ) (ha : algebraicDimension E X ≤ 1) :
    (∃! φ : Z ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y, ∀ x, φ (q x) = p x) ∨
      ∃ (j : RiemannSphere → Y) (A : Contraction e j) (r : Z → A.Space),
        IsBlowdownSequence E 1 r ∧ r ∘ q = A.project ∘ p := by
  obtain ⟨i,_,C,_,hi⟩ := hp.exists_exceptional
  obtain ⟨j,_,D,_,hj⟩ := hq.exists_exceptional
  by_cases he : range i = range j
  · exact .inl (hp.existsUnique_equiv_of_same_curve hq hi hj he)
  have hd := C.disjoint_of_algebraicDimension_le_one D (PointBlowup.finrank_eq_two e) ha he
  obtain ⟨A,B,φ,hφ,_⟩ := hp.exists_commuting_square hq e hi hj C D hd
  exact .inr ⟨_, A, φ ∘ B.project,
    (IsBlowdownSequence.equiv φ).comp (.one B.isPointBlowdown),funext hφ⟩

/-- A given projection to a minimal surface can start with any one
contraction. The remaining map is a sequence shorter by exactly one. -/
theorem IsBlowdownSequence.factor_first_of_algebraicDimension_le_one
    {n : ℕ} (hp : IsBlowdownSequence E n p) (hy : IsMinimalSurface E Y)
    (ha : algebraicDimension E X ≤ 1) (hq : IsPointBlowdown E q) :
    ∃ (k : ℕ) (r : Z → Y), n = k + 1 ∧ IsBlowdownSequence E k r ∧ r ∘ q = p := by
  induction hp generalizing Z hK hX with
  | equiv φ =>
    obtain ⟨i,_,C,_⟩ := hq.exists_exceptional
    exact (hy.no_exceptional _ (C.comp_equiv hy.dimension φ)).elim
  | @step X U Y _ _ _ _ _ _ _ _ _ _ _ _ k f g hf hg ih =>
    let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,hy.dimension])
    rcases hf.same_or_commute_of_algebraicDimension_le_one hq e ha with
      ⟨φ,hφ,_⟩ | ⟨j,A,t,ht,he⟩
    · exact ⟨k,g ∘ φ,rfl,hg.comp_equiv φ,funext fun x ↦ congrArg g (hφ x)⟩
    have H := hf.isModificationOffFinite
    let := H.surjective.compactSpace H.holomorphic.continuous
    let := H.surjective.connectedSpace H.holomorphic.continuous
    have ha' : algebraicDimension E U ≤ 1 := hf.algebraicDimension_eq ▸ ha
    obtain ⟨l,r,hkl,hr,her⟩ := ih hy ha' A.isPointBlowdown
    refine ⟨l+1,r ∘ t,by rw [hkl],hr.comp ht,?_⟩
    rw [comp_assoc,he,← comp_assoc,her]

end ComplexGeometry

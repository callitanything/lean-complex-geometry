module

import ComplexGeometry.Surface.MinimalModel.Sequence.ExchangeDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownSequence
import ComplexGeometry.Surface.MinimalModel.Meromorphic
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The minimal projection factors through any contraction sequence in low algebraic dimension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsBlowdownSequence

open Module

open scoped RiemannSphere

variable {E X Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]
  [FiniteDimensional ℂ E] [hK : CompactSpace X] [hX : ConnectedSpace X]
  {p : X → Y} {q : X → Z}

theorem factor_of_algebraicDimension_le_one
    {n d : ℕ} (hp : IsBlowdownSequence E n p) (hy : IsMinimalSurface E Y)
    (ha : algebraicDimension E X ≤ 1) (hq : IsBlowdownSequence E d q) :
    ∃ (k : ℕ) (r : Z → Y), n = k + d ∧ IsBlowdownSequence E k r ∧ r ∘ q = p := by
  induction hq generalizing n hK hX with
  | equiv φ =>
    exact ⟨n, p ∘ φ.symm, rfl, hp.comp_equiv φ.symm,
      funext fun x ↦ congrArg p (φ.symm_apply_apply x)⟩
  | @step X U Z _ _ _ _ _ _ _ _ _ _ _ _ k f g hf hg ih =>
    obtain ⟨l,r,hnl,hr,her⟩ := hp.factor_first_of_algebraicDimension_le_one hy ha hf
    have H := hf.isModificationOffFinite
    let := H.surjective.compactSpace H.holomorphic.continuous
    let := H.surjective.connectedSpace H.holomorphic.continuous
    have ha' : algebraicDimension E U ≤ 1 := hf.algebraicDimension_eq ▸ ha
    obtain ⟨k',t,hl,ht,het⟩ := ih hr ha'
    exact ⟨k', t, by omega, ht, by rw [← comp_assoc, het, her]⟩

theorem existsUnique_factor_of_algebraicDimension_le_one
    {n d : ℕ} (hp : IsBlowdownSequence E n p) (hy : IsMinimalSurface E Y)
    (ha : algebraicDimension E X ≤ 1) (hq : IsBlowdownSequence E d q) :
    d ≤ n ∧ ∃! r : Z → Y, IsBlowdownSequence E (n - d) r ∧ r ∘ q = p := by
  obtain ⟨k,r,hk,hr,he⟩ := hp.factor_of_algebraicDimension_le_one hy ha hq
  rw [show n - d = k by omega]
  exact ⟨by omega,r,⟨hr,he⟩,fun t ht ↦ hq.surjective.injective_comp_right (ht.2.trans he.symm)⟩

theorem comparison_of_algebraicDimension_le_one
    {n d : ℕ} (hp : IsBlowdownSequence E n p) (hy : IsMinimalSurface E Y)
    (ha : algebraicDimension E X ≤ 1) (hq : IsBlowdownSequence E d q) (hz : IsMinimalSurface E Z) :
    n = d ∧ ∃! φ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Z, ∀ x, φ (p x) = q x := by
  obtain ⟨k,r,hk,hr,he⟩ := hq.factor_of_algebraicDimension_le_one hz ha hp
  have hk0 := hr.length_eq_zero_of_minimal hy
  obtain ⟨φ,hφ⟩ := hr.exists_equiv_of_minimal hy
  have H (x : X) : φ (p x) = q x := (congrFun hφ (p x)).trans (congrFun he x)
  refine ⟨by omega,φ,H,fun ψ hψ ↦ ?_⟩
  ext y
  obtain ⟨x,rfl⟩ := hp.surjective y
  exact (hψ x).trans (H x).symm

end ComplexGeometry.IsBlowdownSequence

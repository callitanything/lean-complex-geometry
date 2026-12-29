module

public import ComplexGeometry.Surface.Ruled.Rational.RationalRuling
public import ComplexGeometry.Surface.Classification.Table.Membership
public import ComplexGeometry.Surface.AlgebraicDimension.Two.MinimalModels

/-!
# Table membership in algebraic dimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module LineCocycle

open scoped ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)
  (ha : algebraicDimension E X = 2)

include ha

/-- A genus-zero ruling contributes to the rational row. For the
other rulings the base itself supplies the witness to positive genus. -/
theorem exists_hasClass_of_algebraic_cases
    (h : (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space))
    (hne : ¬ ∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections <
      Module.finrank ℂ (J.cohomology 2)) :
    ∃ c, M.HasClass c := by
  rcases h with ⟨_,h|e⟩ | ⟨_,h|h|h|h⟩ | ⟨_,h⟩ | ⟨_,h⟩
  · obtain ⟨B,t,c,i,u,k,v,n,p,hp⟩ := h
    have hr : IsRuledSurface E M.Space (curveGenus B) :=
      ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,M.finrank⟩,B,_,_,i,u,k,v,n,p,rfl,hp⟩
    by_cases hg : curveGenus B = 0
    · exact ⟨.rational,(hr.isRationalSurface_iff_genus_zero
        (M.algebraicDimension_eq.symm.trans ha) hne).mpr hg⟩
    exact ⟨.ruled,_,Nat.pos_of_ne_zero hg,hr⟩
  · exact ⟨.rational,isRationalSurface_of_plane M.finrank e.some⟩
  · exact ⟨.k3,h⟩
  · exact ⟨.enriques,h⟩
  · exact ⟨.bielliptic,h⟩
  · exact ⟨.torus,h⟩
  · exact ⟨.properlyElliptic,h⟩
  · exact ⟨.generalType,h⟩

theorem exists_hasClass_of_algebraicDimension_two_or_obstruction :
    (∃ c, M.HasClass c) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
        Module.finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M.Space M.Space) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, Module.finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          Module.finrank ℂ (J.cohomology 2) := by
  rcases M.classification_of_algebraicDimension_two_or_obstruction ha with h|h
  · by_cases he : ∃ J : LineCocycle E M.Space M.Space,
        Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections < Module.finrank ℂ (J.cohomology 2)
    · obtain ⟨J,hJ⟩ := he
      exact .inr (.inr (.inl ⟨J,hJ.ne⟩))
    exact .inl (M.exists_hasClass_of_algebraic_cases ha h he)
  exact .inr h

end ComplexGeometry.MinimalModel

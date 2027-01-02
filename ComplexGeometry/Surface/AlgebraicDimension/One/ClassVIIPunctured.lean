module
import ComplexGeometry.Surface.AlgebraicDimension.One.MatchedLiftPunctured
import ComplexGeometry.Surface.Elliptic.Multiple.MatchedSphericalMap
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberList
import ComplexGeometry.Surface.AlgebraicDimension.One.ClassVII
import ComplexGeometry.Surface.Elliptic.Classification.TwoMultipleCover
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-! # Punctured covers in class VII and algebraic dimension one -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface Module
open scoped RiemannSphere

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B}

/-- A matched spherical base change handles all three-multiple-fiber cases. -/
theorem IsClassVII.hasPuncturedCover_of_spherical_three_multiples
    (hVII : IsClassVII E X) (hb : bettiNumber X 2 = 0) (ha : algebraicDimension E X = 1)
    (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p) (k j : ℕ)
    (hperm : (multipleFiberList f.holomorphic f.surjective).Perm [2,k,j])
    (hkj : (k = 2 ∧ 2 ≤ j) ∨ (k = 3 ∧ (j = 3 ∨ j = 4 ∨ j = 5))) :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X := by
  let : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
  obtain ⟨hg,hsm⟩ := hVII.elliptic_base_and_smooth_fibers f hm
  obtain ⟨q,hq,hclosed,hqs,hqf,hmat⟩ :=
    exists_matched_spherical_three_map f.holomorphic f.surjective hg k j hperm hkj
  have hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
      localMultiplicity q i.val = fiberMultiplicity f.holomorphic f.surjective b := by
    intro b i
    rw [hmat i.val]
    exact congrArg (fiberMultiplicity f.holomorphic f.surjective) i.property
  exact hasPuncturedCover_of_matchedLift f hq hclosed hqs hqf hmatch hsm hVII ha hb

/-- A class VII surface with vanishing second Betti number and algebraic dimension one has a punctured cover. -/
theorem IsClassVII.hasPuncturedCover_of_algebraicDimension_one
    (hVII : IsClassVII E X) (hb : bettiNumber X 2 = 0) (ha : algebraicDimension E X = 1) :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X := by
  let : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
  obtain ⟨C,_,_,_,_,_,_,_,p,f,hm,_,_,hcases⟩ :=
    hVII.exists_elliptic_fibration_with_multiplicities ha hb
  rcases hcases with htwo | ⟨n,hn,hperm⟩ | h3 | h4 | h5
  · exact hVII.hasPuncturedCover_of_elliptic_two_multiples hb f hm htwo
  · exact hVII.hasPuncturedCover_of_spherical_three_multiples hb ha f hm 2 n hperm (Or.inl ⟨rfl,hn⟩)
  · exact hVII.hasPuncturedCover_of_spherical_three_multiples hb ha f hm 3 3 h3 (Or.inr ⟨rfl,Or.inl rfl⟩)
  · exact hVII.hasPuncturedCover_of_spherical_three_multiples hb ha f hm 3 4 h4 (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
  · exact hVII.hasPuncturedCover_of_spherical_three_multiples hb ha f hm 3 5 h5 (Or.inr ⟨rfl,Or.inr (Or.inr rfl)⟩)
end ComplexGeometry

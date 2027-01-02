module

import ComplexGeometry.Algebra.Character.CharacterRank
public import ComplexGeometry.Manifold.OneForm.Cohomology.FirstDeRham
import ComplexGeometry.Manifold.OneForm.Integral.Path
public import ComplexGeometry.Manifold.OneForm.Integral.SmoothEdge
import ComplexGeometry.Manifold.OneForm.Integral.SmoothRepresentative
public import ComplexGeometry.Topology.Cohomology.Real.IntegralValues
import ComplexGeometry.Topology.Homology.Singular.EdgeCycle
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import ComplexGeometry.Topology.Betti.BettiCharacter

/-!
# De Rham classes as functionals on integral homology

Closed forms are integrated over smooth singular chains. This gives all
additive functions on integral homology, in every degree. In degree one it
is the earlier comparison with homology characters. The sign is positive
because an edge is integrated in the direction of its parameter.
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold CategoryTheory Simplicial AlgebraicTopology HomologicalComplex
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

open Singular TauCeti

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

variable (E M) in
/-- The periods of a real de Rham class on integral homology, in every degree, on a σ-compact
Hausdorff smooth manifold with a finite-dimensional real model. The manifold need not be compact,
connected or oriented. The model and the manifold lie in `Type`. -/
def deRhamPeriodEquiv (k : ℕ) :
    deRhamCohomology 𝓘(ℝ,E) M k ≃ₗ[ℝ] (IntegralHomology M k →+ ℝ) :=
  (LinearEquiv.ofBijective (deRhamHom 𝓘(ℝ,E) M k) (bijective_deRhamHom 𝓘(ℝ,E) M k)).trans
    (realValuesEquiv M k)

theorem deRhamPeriodEquiv_apply (k : ℕ) (a : deRhamCohomology 𝓘(ℝ,E) M k)
    (c : IntegralHomology M k) :
    deRhamPeriodEquiv E M k a c = ((TopCat.of M).singularKronecker ℝ k
      (deRhamHom 𝓘(ℝ,E) M k a)).hom (realHomologyMap M k c) := rfl

variable (E M) in
/-- The topological Betti number in every degree is the rank of de Rham
cohomology, also when it is infinite. -/
theorem bettiNumber_eq_rank_deRhamCohomology (k : ℕ) :
    bettiNumber M k = Cardinal.toENat (Module.rank ℝ (deRhamCohomology 𝓘(ℝ,E) M k)) := by
  rw [bettiNumber_eq_rank_homology_characters]
  simpa only [Cardinal.toENat_lift] using
    congrArg Cardinal.toENat (deRhamPeriodEquiv E M k).lift_rank_eq.symm

variable (E M) in
/-- The real dimension of de Rham cohomology is the rank of integral homology,
as natural numbers. Both are zero when the rank is infinite. -/
theorem finrank_deRhamCohomology (k : ℕ) :
    Module.finrank ℝ (deRhamCohomology 𝓘(ℝ,E) M k) = Module.finrank ℤ (IntegralHomology M k) := by
  -- The category of modules gives another, equal action of the integers.
  have h := finrank_real_characters_eq_int (IntegralHomology M k)
  refine (deRhamPeriodEquiv E M k).finrank_eq.trans (h.trans ?_)
  congr 1
  exact Subsingleton.elim _ _

/-- Evaluate a de Rham class on the class of a smooth closed curve. -/
theorem deRhamPeriodEquiv_loop (φ : closedForms 𝓘(ℝ,E) M 1) {x : M} (γ : Path x x)
    {f : ℝ → M} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f) (he : ∀ t : unitInterval, f t = γ t) :
    deRhamPeriodEquiv E M 1 (deRhamCohomology.mk 𝓘(ℝ,E) 1 φ) (hurewicz x (.of (.mk γ))).toAdd =
      (curveSimplex hf).integral φ.val.val := by
  let R := ModuleCat.of ℝ ℝ
  let S : SSet := (smoothSingularSubcomplex 𝓘(ℝ,E) M : SSet)
  let ι := (smoothSingularSubcomplex 𝓘(ℝ,E) M).ι
  let σ := curveSimplex hf
  have hγ : curveEdge hf.continuous = γ.toContinuousMap := ContinuousMap.ext he
  have hloop : γ.toContinuousMap 0 = γ.toContinuousMap 1 := γ.source.trans γ.target.symm
  have h := edge_faces_eq γ.toContinuousMap hloop
  have hσ : ι.app _ σ = (edgeEquiv M).symm γ.toContinuousMap :=
    congrArg (edgeEquiv M).symm hγ
  have hs : S.δ 0 σ = S.δ 1 σ := by
    apply Subtype.ext
    exact (congrArg ((singularSet M).δ 0) hσ).trans (h.trans (congrArg ((singularSet M).δ 1) hσ).symm)
  rw [deRhamPeriodEquiv_apply,← homologyπ_edgeCycle_loop γ h,realHomologyMap_edgeCycle]
  have hk := singularKronecker_deRhamHom_mk_apply 𝓘(ℝ,E) M 1 φ (edgeCycle R σ hs (1 : ℝ))
  have hπ : (smoothSingularHomologyIso 𝓘(ℝ,E) M R 1).hom
      ((S.chainComplex R).homologyπ 1 (edgeCycle R σ hs (1 : ℝ))) =
        ((singularSet M).chainComplex R).homologyπ 1 (edgeCycle R _ h (1 : ℝ)) := by
    have h' : (singularSet M).δ 0 (ι.app _ σ) = (singularSet M).δ 1 (ι.app _ σ) := by rw [hσ,h]
    have hn := homologyπ_naturality (SSet.chainComplexMap ι R) 1
    have hc := edgeCycle_naturality R σ hs ι h'
    have hq : edgeCycle R (ι.app _ σ) h' = edgeCycle R _ h := by congr 1
    rw [smoothSingularHomologyIso_hom]
    refine (ConcreteCategory.congr_hom hn (edgeCycle R σ hs (1 : ℝ))).trans ?_
    exact congrArg (((singularSet M).chainComplex R).homologyπ 1).hom
      (ConcreteCategory.congr_hom (hc.trans hq) (1 : ℝ))
  have hi : (S.chainComplex R).iCycles 1 (edgeCycle R σ hs (1 : ℝ)) =
      S.ιChainComplex (R := R) σ (1 : ℝ) :=
    ConcreteCategory.congr_hom (edgeCycle_iCycles R σ hs) (1 : ℝ)
  have ht := integrationCochain_ιChainComplex (R := ℝ) φ.val.val σ (1 : ℝ)
  refine (congrArg _ hπ.symm).trans (hk.trans ((congrArg _ hi).trans (ht.trans (one_smul ℝ _))))

/-- The period of a closed covector field along a loop is the ordinary
interval integral, on every component of the manifold. -/
theorem deRhamPeriodEquiv_loop_integral (α : closedOneForms E M) {x : M} (γ : Path x x)
    {f : ℝ → M} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ f) (he : ∀ t : unitInterval, f t = γ t) :
    deRhamPeriodEquiv E M 1 (firstDeRhamFormEquiv E M (Submodule.Quotient.mk α))
      (hurewicz x (.of (.mk γ))).toAdd = ∫ t in (0 : ℝ)..1, α.val.coeff f t 1 := by
  rw [firstDeRhamFormEquiv_mk]
  exact (deRhamPeriodEquiv_loop _ γ hf he).trans (integral_curveSimplex hf α.val)

variable [PathConnectedSpace M]

/-- In degree one this is the comparison by periods along loops. -/
theorem deRhamPeriodEquiv_one (a : FirstDeRham E M) :
    deRhamPeriodEquiv E M 1 (firstDeRhamFormEquiv E M a) = firstDeRhamEquiv E M a := by
  apply AddMonoidHom.ext
  intro c
  obtain ⟨α,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  let x : M := Classical.arbitrary M
  obtain ⟨γ,f,rfl,hf,he,-⟩ := exists_smooth_hurewicz E x c
  refine (deRhamPeriodEquiv_loop_integral α γ hf he).trans ?_
  exact (isPeriod_firstDeRhamEquiv E M α).integral_eq γ he fun _ _ ↦ Eventually.of_forall hf

end ComplexGeometry

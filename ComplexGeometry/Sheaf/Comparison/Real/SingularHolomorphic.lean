module

public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic
public import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
public import ANNS.ChapterII.CechBaseSingular

/-!
# From singular cohomology to the structure sheaf

Use the inverse comparison with locally constant coefficients. This
construction respects change of coefficients and holomorphic pullback.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E F : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] {f : M → N}
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable (E M) [T2Space M] [ParacompactSpace M]

/-- Change from singular coefficients to the sheaf of holomorphic functions. -/
def singularToHolomorphic (φ : G →+ ℂ) (q : ℕ) :
    SingularCohomology M G q →+ holomorphicCohomology E M q :=
  (Sheaf.H.map (constantToHolomorphic E M φ) q).comp
    (SingularEdge.sheaf (X := TopCat.of M)
      (locallyContractible_of_real_model E M) G q).symm.toAddMonoidHom

theorem singularToHolomorphic_cover (φ : G →+ ℂ) {ι : Type} {U : ι → Opens M}
    (hU : iSup U = ⊤) {q : ℕ} (a : Hc (GX (TopCat.of M) G) U q) :
    singularToHolomorphic E M φ q (SingularEdge.toSingular (X := TopCat.of M) (U := U) hU G q a) =
      Sheaf.H.map (constantToHolomorphic E M φ) q (kappa (GX (TopCat.of M) G) q hU a) := by
  change Sheaf.H.map (constantToHolomorphic E M φ) q
    ((SingularEdge.sheaf (X := TopCat.of M) (locallyContractible_of_real_model E M) G q).symm
      (SingularEdge.toSingular hU G q a)) = _
  rw [← SingularEdge.sheaf_kappa (locallyContractible_of_real_model E M) hU,
    AddEquiv.symm_apply_apply]

theorem singularToHolomorphic_coeff (ψ : H →ₗ[ℤ] G) (φ : G →+ ℂ) {q : ℕ}
    (a : SingularCohomology M H q) :
    singularToHolomorphic E M φ q
        (ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
          (ANNS.SmallSingular.singular (TopCat.of M)) ψ q a) =
      singularToHolomorphic E M (φ.comp ψ.toAddMonoidHom) q a := by
  let hM := locallyContractible_of_real_model E M
  let b := (SingularEdge.sheaf (X := TopCat.of M) hM H q).symm a
  have hn := SingularEdge.sheaf_natural hM ψ b
  have hb : (SingularEdge.sheaf (X := TopCat.of M) hM G q).symm
      (ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
        (ANNS.SmallSingular.singular (TopCat.of M)) ψ q a) =
      Sheaf.H.map (coefficient (TopCat.of M) ψ) q b := by
    apply (SingularEdge.sheaf (X := TopCat.of M) hM G q).injective
    simpa only [AddEquiv.apply_symm_apply, b] using hn.symm
  change Sheaf.H.map (constantToHolomorphic E M φ) q
    ((SingularEdge.sheaf (X := TopCat.of M) hM G q).symm
      (ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
        (ANNS.SmallSingular.singular (TopCat.of M)) ψ q a)) =
    Sheaf.H.map (constantToHolomorphic E M (φ.comp ψ.toAddMonoidHom)) q b
  rw [hb, ← Sheaf.H.map_comp_apply, constantToHolomorphic_comp]

variable {E M} [T2Space N] [ParacompactSpace N]

theorem singularToHolomorphic_pullback (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    (φ : G →+ ℂ) {q : ℕ} (a : SingularCohomology N G q) :
    singularToHolomorphic E M φ q (singularPullback G ⟨f, hf.continuous⟩ q a) =
      holomorphicCohomologyPullback hf q (singularToHolomorphic F N φ q a) := by
  let hM := locallyContractible_of_real_model E M
  let hN := locallyContractible_of_real_model F N
  let Fmap := TopCat.ofHom ⟨f, hf.continuous⟩
  let b := (SingularEdge.sheaf (X := TopCat.of N) hN G q).symm a
  have hn := BaseMap.sheaf_pull Fmap hN hM b
  have hb : (SingularEdge.sheaf (X := TopCat.of M) hM G q).symm
      (singularPullback G ⟨f, hf.continuous⟩ q a) = BaseMap.pullConstant Fmap G q b := by
    apply (SingularEdge.sheaf (X := TopCat.of M) hM G q).injective
    change (SingularEdge.sheaf (X := TopCat.of M) hM G q) (BaseMap.pullConstant Fmap G q b) =
      singularPullback G ⟨f, hf.continuous⟩ q ((SingularEdge.sheaf (X := TopCat.of N) hN G q) b) at hn
    simpa only [AddEquiv.apply_symm_apply, b] using hn.symm
  change Sheaf.H.map (constantToHolomorphic E M φ) q
    ((SingularEdge.sheaf (X := TopCat.of M) hM G q).symm
      (singularPullback G ⟨f, hf.continuous⟩ q a)) =
    BaseMap.pullSheaf Fmap (holomorphicAdditiveMap hf) q
      (Sheaf.H.map (constantToHolomorphic F N φ) q b)
  rw [hb]
  exact (BaseMap.pullSheaf_square Fmap (BaseMap.constant Fmap G) (holomorphicAdditiveMap hf)
    (constantToHolomorphic F N φ) (constantToHolomorphic E M φ)
    (constantToHolomorphic_natural hf φ) b).symm

end ComplexGeometry

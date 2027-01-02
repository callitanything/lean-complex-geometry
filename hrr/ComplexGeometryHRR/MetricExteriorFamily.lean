module

public import ComplexGeometryHRR.MetricTangentIso
import AtiyahSinger.Topology.ExteriorFamilyContinuity
public import AtiyahSinger.Algebra.ExteriorTopology
public import AtiyahSinger.Topology.ExteriorBundle

@[expose] public section

/-! The inverse metric dual gives continuous exterior parity frames on
the actual tangent bundle over each fixed display. -/
noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open scoped Bundle Manifold Topology
attribute [local instance] holTangentNorm holTangentNormedSpace
  exteriorAlgebraNormedAddCommGroup exteriorAlgebraNormedSpace
  exteriorTopology exteriorParityTopology isFiniteRank_exteriorParity isFiniteRank_model
  isFiniteRank_pullback

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n) (g : Fundamental.Metric b)

local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

theorem display_metric_exterior_family (i : X) (δ : ZMod 2) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    let U := (fixedDisplay b P i).base
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology (H n) (Bundle.Trivial U (H n))
    let t := displayTangentMetricIso (P := P) b g i
    let Q := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ
    letI := modelTopology Q (Bundle.Trivial U Q)
    ∃ d : Iso (Bundle.Trivial U Q)
        ((f : U → X) *ᵖ (fun x ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (HT x)) δ)),
      ∀ (x : U) (w : Q), (d.linearEquiv x w).val =
        ExteriorAlgebra.map (t.linearEquiv x).symm.toLinearMap w.val := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let := isFiniteRank_model (H n) HT
  let U := (fixedDisplay b P i).base
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let := modelTopology (H n) (Bundle.Trivial U (H n))
  let t := displayTangentMetricIso (P := P) b g i
  let q (x : U) : H n →ₗ[ℂ] HT x.val := (t.linearEquiv x).symm.toLinearMap
  have hq : ∀ x, Function.Bijective (q x) := fun x ↦ (t.linearEquiv x).symm.bijective
  have hc : Continuous (fun p : U × H n ↦ (⟨f p.1, q p.1 p.2⟩ : TotalSpace Unit HT)) := by
    let e := (unitTotalHomeomorph (H n) (Bundle.Trivial U (H n))).trans
      (Bundle.Trivial.homeomorphProd U (H n))
    have ht := t.continuous_symm.comp e.symm.continuous
    exact (continuous_snd.comp (inducing_pullbackTotalSpaceEmbedding Unit HT f).continuous).comp ht
  exact exists_exteriorParity_family_iso f q hq hc δ

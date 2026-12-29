/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Riemannian/SelfDual/Eigenbundle.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.AlternatingForm
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The self-dual and anti-self-dual eigenbundles of differential forms

On an oriented Riemannian manifold `M` of dimension `k + k` with `k` even, the fibrewise Hodge star
`TauCeti.formHodgeStarCLM` on middle-degree real `k`-forms is a self-adjoint involution on every
fibre `Λᵏ T*_x M`. Each fibre splits orthogonally into its `+1`-eigenspace `Λ⁺_x` of self-dual
covectors (`TauCeti.selfDualSubspace`) and its `-1`-eigenspace `Λ⁻_x` of anti-self-dual covectors
(`TauCeti.antiSelfDualSubspace`), cut out by the complementary projections
`P⁺_x = (1 + ⋆) / 2` (`TauCeti.selfDualProjCLM`, `TauCeti.selfDualProj`) and `P⁻_x = (1 - ⋆) / 2`
(`TauCeti.antiSelfDualProjCLM`, `TauCeti.antiSelfDualProj`), both of dimension
`(k + k).choose k / 2` when `0 < k` (`3` when `k = 2`); see
`TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic` for this fibrewise theory.

For a `C^n` Riemannian metric on a `C^(n+1)` manifold (with corners), the fibrewise operators
`P⁺ = (1 + ⋆) / 2` and `P⁻ = (1 - ⋆) / 2` are `C^n` sections of the endomorphism bundle of
`Λᵏ T*M` in every middle degree (`TauCeti.contMDiff_selfDualProjCLM` and
`TauCeti.contMDiff_antiSelfDualProjCLM`). When `k` is even, they are projections of constant rank
across each trivialization of `Λᵏ T*M`, so the operator-range frame criterion
`Bundle.Trivialization.exists_isSubbundleFrameOn_map_symmₗ` produces `C^n` local subbundle frames
for `Λ⁺` and `Λ⁻` near every point (`TauCeti.hasLocalContMDiffSubbundleFrames_selfDualSubspace` and
`TauCeti.hasLocalContMDiffSubbundleFrames_antiSelfDualSubspace`, together with the rank-three
four-manifold specializations `TauCeti.hasLocalContMDiffSubbundleFrames_selfDualSubspace_two` and
`TauCeti.hasLocalContMDiffSubbundleFrames_antiSelfDualSubspace_two`). Upgrading `Λ⁺` and `Λ⁻` from
submodules of differential forms to smooth Riemannian vector bundles provides the bundle total
spaces, inner products, and section spaces needed in four-manifold gauge theory (such as target
bundles for self-dual curvature equations and Clifford actions on spinor bundles). Consequently:

* `Λ⁺` and `Λ⁻` are `C^n` real vector subbundles of `Λᵏ T*M`, with canonical inclusions that are
  `C^n` smooth embeddings of total spaces;
* `P⁺` and `P⁻` corestrict to `C^n` bundle retractions `Λᵏ T*M → Λ⁺` and `Λᵏ T*M → Λ⁻`, assembling
  into a `C^n` direct-sum diffeomorphism `Λ⁺ ⊕ Λ⁻ ≃ₘ^n Λᵏ T*M`
  (`TauCeti.selfDualProdAntiSelfDualDiffeomorph`);
* the pointwise Gram inner product `TauCeti.alternatingFormInner` restricts via
  `TauCeti.alternatingFormSubbundleRiemannianMetric` to `C^n` Riemannian bundle metrics on `Λ⁺` and
  `Λ⁻` (`TauCeti.selfDualRiemannianMetric` and `TauCeti.antiSelfDualRiemannianMetric`);
* smooth sections `ContMDiffSection` of `Λ⁺` and `Λ⁻` correspond `ℝ`-linearly to the submodules
  `TauCeti.SmoothForm.selfDualForms` and `TauCeti.SmoothForm.antiSelfDualForms` of smooth
  self-dual and anti-self-dual differential forms (`TauCeti.selfDualContMDiffSectionEquiv` and
  `TauCeti.antiSelfDualContMDiffSectionEquiv`).

## Usage note

The induced subspace topologies on the total spaces of `Λ⁺` and `Λ⁻` are registered globally as
`TauCeti.instTopologicalSpaceTotalSpaceSelfDualSubspace` and
`TauCeti.instTopologicalSpaceTotalSpaceAntiSelfDualSubspace`. Because the orientation `o` and rank
`r` are explicit parameters rather than typeclasses, callers install the bundle structures locally
from a frame witness `hsd : HasLocalContMDiffSubbundleFrames ...` via `letI := hsd.fiberBundle`,
`letI := hsd.vectorBundle`, and `letI := hsd.contMDiffVectorBundle`. On a four-manifold the smooth
structures are named, so that a file can install them with
`attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
selfDualContMDiffVectorBundleTwo`.

## Main definitions

* `TauCeti.selfDualBundleProj`, `TauCeti.antiSelfDualBundleProj`: the bundle projections
  `Λᵏ T*M → Λ⁺` and `Λᵏ T*M → Λ⁻` on total spaces for even `k`.
* `TauCeti.selfDualProdAntiSelfDualDiffeomorph` and
  `TauCeti.selfDualProdAntiSelfDualDiffeomorphTwo`: the `C^n` direct-sum bundle diffeomorphism
  `Λ⁺ ⊕ Λ⁻ ≃ₘ^n Λᵏ T*M` and its rank-three four-manifold specialization.
* `TauCeti.selfDualRiemannianMetric`, `TauCeti.antiSelfDualRiemannianMetric`: the induced `C^n`
  Riemannian bundle metrics on `Λ⁺` and `Λ⁻`.
* `TauCeti.selfDualFiberBundleTwo`, `TauCeti.antiSelfDualFiberBundleTwo`: the smooth bundle
  structures of `Λ⁺` and `Λ⁻` on a four-manifold, named for use as local instances, with
  `TauCeti.selfDualVectorBundleTwo`, `TauCeti.selfDualContMDiffVectorBundleTwo` and their
  anti-self-dual analogues.
* `TauCeti.selfDualContMDiffSectionEquiv`, `TauCeti.antiSelfDualContMDiffSectionEquiv`,
  `TauCeti.selfDualContMDiffSectionEquivTwo`, `TauCeti.antiSelfDualContMDiffSectionEquivTwo`:
  the `ℝ`-linear equivalences between smooth subbundle sections of `Λ±` and smooth (anti-)self-dual
  differential forms.

## Main results

* `TauCeti.contMDiff_selfDualProjCLM`, `TauCeti.contMDiff_antiSelfDualProjCLM`: `C^n` regularity
  of the fibrewise `(1 ± ⋆) / 2` operators as `Hom`-bundle sections.
* `TauCeti.hasLocalContMDiffSubbundleFrames_selfDualSubspace_of_finrank`,
  `TauCeti.hasLocalContMDiffSubbundleFrames_antiSelfDualSubspace_of_finrank`,
  `TauCeti.hasLocalContMDiffSubbundleFrames_selfDualSubspace`,
  `TauCeti.hasLocalContMDiffSubbundleFrames_antiSelfDualSubspace`,
  `TauCeti.hasLocalContMDiffSubbundleFrames_selfDualSubspace_two`,
  `TauCeti.hasLocalContMDiffSubbundleFrames_antiSelfDualSubspace_two`: existence of `C^n` local
  subbundle frames for `Λ⁺` and `Λ⁻`.
* `TauCeti.isSmoothEmbedding_selfDualSubspace_inclusion`,
  `TauCeti.isSmoothEmbedding_antiSelfDualSubspace_inclusion`: the total spaces of `Λ⁺` and `Λ⁻`
  are `C^n`-smoothly embedded in `Λᵏ T*M`.
* `TauCeti.contMDiff_selfDualBundleProj`, `TauCeti.contMDiff_antiSelfDualBundleProj`: `C^n`
  regularity of the codomain-restricted bundle projections onto `Λ⁺` and `Λ⁻`.
* `TauCeti.contMDiff_section_selfDualSubspace_iff`,
  `TauCeti.contMDiff_section_antiSelfDualSubspace_iff`: a section of `Λ±` is `C^n` into the
  subbundle total space if and only if the underlying rough `k`-form satisfies `IsSmoothForm I n`.

## References

* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. R. Soc. Lond. A 362 (1978), 425–461, §1.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University
  Press (1990), §1.1.
* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press (1996), Chapter 4.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Lemma 10.32.
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E]

section SubbundleTopology

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}

/-- The total space of the self-dual subbundle `Λ⁺` carries the subspace topology induced from the
exterior `k`-form bundle (`TauCeti.subbundleTopology`). -/
instance instTopologicalSpaceTotalSpaceSelfDualSubspace
    (o : Manifold.Orientation I M (Fin (k + k))) {F' : Type*} :
    TopologicalSpace (TotalSpace F' fun x ↦ selfDualSubspace o x) :=
  subbundleTopology (E [⋀^Fin k]→L[ℝ] ℝ) (selfDualSubspace o)

end SubbundleTopology

/-! ### Smoothness of `(1 ± ⋆) / 2` and local subbundle frames -/

section SubbundleFrames

variable {n : WithTop ℕ∞} [IsManifold I 1 M] [IsManifold I (n + 1) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

/-- **The fibrewise operator `P⁺ = (1 + ⋆) / 2` is a `C^n` section of the endomorphism bundle** of
`Λᵏ T*M`, for a `C^n` metric on a `C^(n+1)` manifold (the self-dual projection when `k` is
even). -/
theorem contMDiff_selfDualProjCLM (o : Manifold.Orientation I M (Fin (k + k))) :
    ContMDiff I (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y : M ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
          TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
        x (selfDualProjCLM o x)) := by
  have := TangentBundle.contMDiffVectorBundle (n := n) (I := I) (M := M)
  let F := E [⋀^Fin k]→L[ℝ] ℝ
  let V : M → Type _ := fun y ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ
  have hid : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y : M ↦ V y →L[ℝ] V y) x (.id ℝ (V x))) :=
    contMDiff_id_endomorphism
  simp_rw [selfDualProjCLM_def]
  exact (contMDiff_const (c := (2⁻¹ : ℝ))).smul_section
    (hid.add_section (contMDiff_formHodgeStarCLM o rfl))

/-- **Local `C^n` subbundle frames for `Λ⁺` of prescribed constant rank `r`.** Whenever `k` is even
and every fibre `selfDualSubspace o x` has dimension `r`, `selfDualSubspace o` admits `C^n` local
subbundle frames indexed by `Fin r` near every point of `M`. -/
theorem hasLocalContMDiffSubbundleFrames_selfDualSubspace_of_finrank
    (o : Manifold.Orientation I M (Fin (k + k))) (hk : Even k)
    {r : ℕ} (hr : ∀ x, finrank ℝ (selfDualSubspace o x) = r) :
    HasLocalContMDiffSubbundleFrames I n (E [⋀^Fin k]→L[ℝ] ℝ) (Fin r) (selfDualSubspace o) := by
  have := TangentBundle.contMDiffVectorBundle (n := n) (I := I) (M := M)
  refine hasLocalContMDiffSubbundleFrames_iff.mpr fun x₀ ↦ ?_
  let F := E [⋀^Fin k]→L[ℝ] ℝ
  let V : M → Type _ := fun x ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
  let e := trivializationAt F V x₀
  let A : M → F →L[ℝ] F := fun y ↦
    ContinuousLinearMap.inCoordinates F V F V x₀ y x₀ y (selfDualProjCLM o y)
  have hA : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F) n A e.baseSet := by
    have hsec := ((trivializationAt (F →L[ℝ] F) (fun y ↦ V y →L[ℝ] V y) x₀).contMDiffOn_section_iff
      e.open_baseSet (fun _ hy ↦ by rw [hom_trivializationAt_baseSet]; exact ⟨hy, hy⟩)).mp
      (contMDiff_selfDualProjCLM (n := n) o).contMDiffOn
    exact hsec.congr fun y _ ↦ by simp [A, hom_trivializationAt_apply]
  have hrank : ∀ y ∈ e.baseSet, finrank ℝ (A y).range = r := fun y hy ↦ by
    rw [ContinuousLinearMap.finrank_range_inCoordinates hy hy, range_selfDualProjCLM o hk y, hr y]
  obtain ⟨U, hUe, hU, hx₀U, X, hX, hXn⟩ :=
    e.exists_isSubbundleFrameOn_map_symmₗ e.open_baseSet Subset.rfl hA hrank
      (FiberBundle.mem_baseSet_trivializationAt F V x₀)
  refine ⟨U, hU, hx₀U, X, ⟨hX.continuousOn, hX.linearIndependent, fun {y} hy ↦ ?_⟩, hXn⟩
  have hy' : y ∈ e.baseSet := hUe hy
  rw [hX.span_eq hy, ContinuousLinearMap.range_inCoordinates hy' hy', range_selfDualProjCLM o hk y,
    ← Submodule.map_comp]
  have hid : (e.symmₗ ℝ y).comp
      ((e.continuousLinearEquivAt ℝ y hy').toLinearEquiv : V y →ₗ[ℝ] F) = LinearMap.id := by
    ext α
    simp [e.symmₗ_apply hy', Trivialization.continuousLinearEquivAt_apply,
      e.symm_apply_apply_mk hy' α]
  rw [hid, Submodule.map_id]

/-- **On an oriented Riemannian four-manifold, the self-dual two-form bundle `Λ⁺` has `C^n` local
frames of rank three** (model fibre `Fin 3 → ℝ`). -/
theorem hasLocalContMDiffSubbundleFrames_selfDualSubspace_two
    (o : Manifold.Orientation I M (Fin (2 + 2))) :
    HasLocalContMDiffSubbundleFrames I n (E [⋀^Fin 2]→L[ℝ] ℝ) (Fin 3) (selfDualSubspace o) :=
  hasLocalContMDiffSubbundleFrames_selfDualSubspace_of_finrank o even_two
    (finrank_selfDualSubspace_two o)

end SubbundleFrames

/-! ### Subbundle inclusions, smooth embeddings, retractions, and direct-sum splitting -/

section BundleSplitting

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}

section SmoothSplitting

variable {n : WithTop ℕ∞} [IsManifold I (n + 1) M]

/-- The canonical inclusion `Λ⁺ → Λᵏ T*M` of total spaces is `C^n`. -/
theorem contMDiff_selfDualSubspace_inclusion (o : Manifold.Orientation I M (Fin (k + k)))
    {r : ℕ}
    (hsd : HasLocalContMDiffSubbundleFrames I n (E [⋀^Fin k]→L[ℝ] ℝ) (Fin r)
      (selfDualSubspace o)) :
    letI := hsd.fiberBundle
    letI := hsd.vectorBundle
    ContMDiff (I.prod 𝓘(ℝ, Fin r → ℝ)) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) n
      (fun v : TotalSpace (Fin r → ℝ) (fun x ↦ selfDualSubspace o x) ↦
        (⟨v.proj, v.snd⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) := by
  have := TangentBundle.contMDiffVectorBundle (n := n) (I := I) (M := M)
  exact hsd.contMDiff_totalSpace_inclusion

variable [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

end SmoothSplitting

end BundleSplitting

/-! ### Induced `C^n` Riemannian bundle metrics on `Λ⁺` and `Λ⁻` -/

section RiemannianMetric

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}

end RiemannianMetric

/-! ### Smooth sections of `Λ⁺` and `Λ⁻` vs. `SmoothForm.selfDualForms` -/

section Sections

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}

/-- A section `s : ∀ x, selfDualSubspace o x` is `C^n` into the subbundle total space of `Λ⁺` if
and only if the underlying rough `k`-form `x ↦ (s x : Λᵏ T*_x M)` satisfies `IsSmoothForm I n`. -/
theorem contMDiff_section_selfDualSubspace_iff {n : WithTop ℕ∞} [IsManifold I (n + 1) M]
    (o : Manifold.Orientation I M (Fin (k + k))) {r : ℕ}
    (hsd : HasLocalContMDiffSubbundleFrames I n (E [⋀^Fin k]→L[ℝ] ℝ) (Fin r)
      (selfDualSubspace o))
    (s : ∀ x, selfDualSubspace o x) :
    letI := hsd.fiberBundle
    letI := hsd.vectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, Fin r → ℝ)) n
        (fun x ↦ (⟨x, s x⟩ : TotalSpace (Fin r → ℝ) fun y ↦ selfDualSubspace o y)) ↔
      IsSmoothForm I n (fun x ↦ (s x : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) := by
  have := TangentBundle.contMDiffVectorBundle (n := n) (M := M) (I := I)
  let := hsd.fiberBundle
  let := hsd.vectorBundle
  rw [isSmoothForm_def]
  exact ⟨fun hs ↦ (contMDiff_selfDualSubspace_inclusion o hsd).comp hs,
    fun hφ x ↦ hsd.contMDiffAt_totalSpace_mk le_rfl (hφ x) fun y ↦ (s y).property⟩

section SmoothInfty

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Linear equivalence between smooth sections of `Λ⁺` and `SmoothForm.selfDualForms`.** -/
def selfDualContMDiffSectionEquiv (o : Manifold.Orientation I M (Fin (k + k))) {r : ℕ}
    (hsd : HasLocalContMDiffSubbundleFrames I ∞ (E [⋀^Fin k]→L[ℝ] ℝ) (Fin r)
      (selfDualSubspace o)) :
    letI := hsd.fiberBundle
    letI := hsd.vectorBundle
    ContMDiffSection I (Fin r → ℝ) ∞ (fun x ↦ selfDualSubspace o x) ≃ₗ[ℝ]
      SmoothForm.selfDualForms o :=
  haveI : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  letI := hsd.fiberBundle
  letI := hsd.vectorBundle
  { toFun := fun s ↦
      ⟨⟨fun x ↦ (s x : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ),
          ((contMDiff_section_selfDualSubspace_iff o hsd s).1 s.contMDiff).mem_smoothBundleForms⟩,
        SmoothForm.coe_mem_selfDualForms_iff.1
          (RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.2 fun x ↦ (s x).property)⟩
    invFun := fun α ↦
      { toFun := fun x ↦
          ⟨((α : SmoothForm I M ℝ k) : RoughForm I M ℝ k) x,
            RoughForm.mem_selfDualForms_iff_forall_mem_selfDualSubspace.1
              (SmoothForm.coe_mem_selfDualForms_iff.2 α.property) x⟩
        contMDiff_toFun :=
          (contMDiff_section_selfDualSubspace_iff o hsd _).2 α.val.isSmoothForm }
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun s ↦ by
      ext x
      rfl
    right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }

/-- **The fibre bundle structure of `Λ⁺` on a four-manifold**: the bundle of self-dual two-forms
of an oriented smooth Riemannian four-manifold, with model fibre `Fin 3 → ℝ`, from its smooth local
frames. It is the structure of the domain of `TauCeti.selfDualContMDiffSectionEquivTwo`; use it as
a local instance, together with `TauCeti.selfDualVectorBundleTwo` and
`TauCeti.selfDualContMDiffVectorBundleTwo`. -/
abbrev selfDualFiberBundleTwo (o : Manifold.Orientation I M (Fin (2 + 2))) :
    FiberBundle (Fin 3 → ℝ) (fun x ↦ selfDualSubspace o x) :=
  haveI : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  (hasLocalContMDiffSubbundleFrames_selfDualSubspace_two (n := ∞) o).fiberBundle

/-- `Λ⁺` is a vector bundle on a four-manifold, for `TauCeti.selfDualFiberBundleTwo`. -/
theorem selfDualVectorBundleTwo (o : Manifold.Orientation I M (Fin (2 + 2))) :
    letI := selfDualFiberBundleTwo o
    VectorBundle ℝ (Fin 3 → ℝ) (fun x ↦ selfDualSubspace o x) :=
  haveI : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  (hasLocalContMDiffSubbundleFrames_selfDualSubspace_two (n := ∞) o).vectorBundle

/-- `Λ⁺` is a smooth vector bundle on a four-manifold, for `TauCeti.selfDualFiberBundleTwo`. -/
theorem selfDualContMDiffVectorBundleTwo (o : Manifold.Orientation I M (Fin (2 + 2))) :
    letI := selfDualFiberBundleTwo o
    letI := selfDualVectorBundleTwo o
    ContMDiffVectorBundle ∞ (Fin 3 → ℝ) (fun x ↦ selfDualSubspace o x) I :=
  haveI : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  (hasLocalContMDiffSubbundleFrames_selfDualSubspace_two (n := ∞) o).contMDiffVectorBundle

/-- **Four-manifold smooth self-dual section equivalence**: on an oriented smooth Riemannian
four-manifold, smooth sections of the rank-three vector bundle `Λ⁺` (model fibre `Fin 3 → ℝ`) are
linearly equivalent to `SmoothForm.selfDualForms o`. -/
def selfDualContMDiffSectionEquivTwo (o : Manifold.Orientation I M (Fin (2 + 2))) :
    letI := selfDualFiberBundleTwo o
    letI := selfDualVectorBundleTwo o
    ContMDiffSection I (Fin 3 → ℝ) ∞ (fun x ↦ selfDualSubspace o x) ≃ₗ[ℝ]
      SmoothForm.selfDualForms o :=
  haveI : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  selfDualContMDiffSectionEquiv o (hasLocalContMDiffSubbundleFrames_selfDualSubspace_two o)

/-- `selfDualContMDiffSectionEquivTwo.symm` evaluates at `x` to the value of the smooth self-dual
two-form at `x`. -/
@[simp]
theorem selfDualContMDiffSectionEquivTwo_symm_apply_coe
    (o : Manifold.Orientation I M (Fin (2 + 2)))
    (α : SmoothForm.selfDualForms o) (x : M) :
    letI := selfDualFiberBundleTwo o
    letI := selfDualVectorBundleTwo o
    (((selfDualContMDiffSectionEquivTwo o).symm α) x :
      TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) =
      ((α : SmoothForm I M ℝ 2) : RoughForm I M ℝ 2) x :=
  (rfl)

end SmoothInfty

end Sections

end TauCeti

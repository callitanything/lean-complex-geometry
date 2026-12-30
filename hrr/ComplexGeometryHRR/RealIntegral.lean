/-
The compact comparison is adapted from
AtiyahSinger/Geometry/SpinDiracCharacteristic.lean and
AtiyahSinger/Topology/{RealThomIntegralNaturality,ComplexCohomologyThomNaturality}.lean,
Lean-Atiyah-Singer, revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. Use the given tangent orientation
and a real-linear identification with the fibers of a complex bundle.
-/
module

public import ComplexGeometryHRR.FiberOrientation
public import AtiyahSinger.Geometry.TangentFiberIntegration
public import AtiyahSinger.Topology.CohomologyThomNaturality
public import AtiyahSinger.Topology.ComplexBundleCohomologyThom
public import AtiyahSinger.Topology.CompactSupportCohomologyProperFunctoriality

@[expose] public section

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open scoped Bundle Manifold ContDiff

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
local notation "W" => EuclideanSpace ℝ (Fin m)

section Tangent

variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ X]
local notation "T" => (TangentSpace 𝓘(ℝ, W) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The two ordered Thom maps have the same forward map, hence the
same inverse. The orientation here is arbitrary. -/
theorem tangent_integral_eq (g : SmoothTangentMetric (n := m) (M := X))
    (O : HomologicalOrientation m X) (p : ℕ) :
    letI : RiemannianBundle T := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle W T :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    tangentCohomologyFiberIntegral g O p =
      compactSupportCohomologyFiberIntegral ℚ m T
        (tangentCohomologyOrientation g O).rationalization p := by
  let : RiemannianBundle T := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle W T :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let o := (tangentCohomologyOrientation g O).rationalization
  have h : tangentCohomologyThomEquiv g O p =
      compactBaseCohomologyThomEquiv ℚ m T o p := by
    apply LinearEquiv.ext
    intro a
    change compactSupportCohomologyThomMap ℚ m T o p
      ((compactSupportCohomologyIso ℚ X p).inv a) = _
    rw [compactSupportCohomologyThomMap_compact]
    exact congrArg (cohomologyZeroSectionPushforward ℚ m T o p)
      (congrArg (fun f ↦ f a) (compactSupportCohomologyIso ℚ X p).inv_hom_id)
  exact congrArg (fun e ↦ e.symm.toLinearMap) h

end Tangent

variable (S : X → Type) [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin m)) S)]
  [FiberBundle (EuclideanSpace ℝ (Fin m)) S] [VectorBundle ℝ (EuclideanSpace ℝ (Fin m)) S]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m)) S] (o : CohomologyOrientation ℤ m S)
  {F : X → Type} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (h : ContinuousHermitianMetric F) (r : ℕ) (hr : ∀ x, Module.finrank ℂ (F x) = r)

def supportedDegree {Z : Type} [TopologicalSpace Z] {k l : ℕ} (h : k = l)
    (a : compactSupportCohomology ℚ Z k) : compactSupportCohomology ℚ Z l :=
  (eqToIso (congrArg (compactSupportCohomology ℚ Z) h)).hom a

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Push a compactly supported class down to the same base by the real
or the complex bundle, under the explicit fiber orientation equality. -/
theorem real_complex_integral (dim : m = 2 * r)
    (U : TotalSpace W S ≃ₜ TotalSpace Unit F) :
    letI : ∀ x, NormedAddCommGroup (F x) := h.fiberNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (F x) := h.fiberInnerProductSpace
    letI : ∀ x, InnerProductSpace ℝ (F x) := h.realFiberInnerProductSpace
    letI := nativeModelTopology F (EuclideanSpace ℝ (Fin (2 * r)))
    letI := h.realNativeFiberBundle r hr
    letI := h.realNativeVectorBundle r hr
    letI := h.realNativeRiemannianBundle r hr
    ∀ (e : ∀ x, S x ≃L[ℝ] F x),
      (∀ x v, U ⟨x, v⟩ = ⟨x, e x v⟩) →
      (∀ x, relativeSingularCohomologyPullback ℚ (⟨e x, (e x).continuous⟩ : C(S x, F x))
        (A := {v : S x | v ≠ 0}) (B := {w : F x | w ≠ 0})
        (fun _ hv hz ↦ hv ((e x).injective (hz.trans (e x).map_zero.symm))) (2 * r)
        ((h.complexCohomologyOrientation r hr).rationalization.fiberClass x) =
          localDegree dim (o.rationalization.fiberClass x)) →
      ∀ (p : ℕ) (a : compactSupportCohomology ℚ (TotalSpace Unit F) (p + 2 * r)),
        compactSupportCohomologyFiberIntegral ℚ m S o.rationalization p
          (compactSupportCohomologyHomeomorphPullback ℚ U (p + m)
            (supportedDegree (congrArg (p + ·) dim.symm) a)) =
          h.complexCohomologyFiberIntegral r hr p a := by
  subst m
  let : ∀ x, NormedAddCommGroup (F x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (F x) := h.fiberInnerProductSpace
  let : ∀ x, InnerProductSpace ℝ (F x) := h.realFiberInnerProductSpace
  let Z := EuclideanSpace ℝ (Fin (2 * r))
  let := nativeModelTopology F Z
  let := h.realNativeFiberBundle r hr
  let := h.realNativeVectorBundle r hr
  let := h.realNativeRiemannianBundle r hr
  intro e hu ho p a
  let H := nativeModelTotalHomeomorph F Z
  let G : C(TotalSpace Z S, TotalSpace Z F) := ⟨U.trans H.symm, (U.trans H.symm).continuous⟩
  have hp : IsProperMap G := (U.trans H.symm).isProperMap
  have hg (x : X) : G.comp (bundleFiberInclusion (2 * r) S x) =
      (bundleFiberInclusion (2 * r) F x).comp ⟨e x, (e x).continuous⟩ := by
    apply ContinuousMap.ext
    intro v
    exact congrArg H.symm (hu x v)
  have hn : Set.MapsTo G (bundleNonzero (2 * r) S) (bundleNonzero (2 * r) F) := by
    rintro ⟨x, v⟩ hv
    have he : G ⟨x, v⟩ = ⟨x, e x v⟩ := congrArg H.symm (hu x v)
    rw [he]
    exact fun hz ↦ hv ((e x).injective (hz.trans (e x).map_zero.symm))
  let u := (h.complexCohomologyOrientation r hr).rationalization
  let z := compactSupportCohomologyHomeomorphPullback ℚ H (p + 2 * r) a
  let Q := compactBaseCohomologyThomEquiv ℚ (2 * r) F u p
  have hc := cohomologyZeroSectionPushforward_pullback ℚ (2 * r) S F
    o.rationalization u (ContinuousMap.id X) G hn e hg ho hp p (Q.symm z)
  have ht : cohomologyZeroSectionPushforward ℚ (2 * r) F u p (Q.symm z) =
      compactSupportCohomologyHomeomorphPullback ℚ H (p + 2 * r) a :=
    Q.apply_symm_apply z
  have hid : singularCohomologyPullback ℚ (ContinuousMap.id X) p = 𝟙 _ :=
    (singularCohomologyFunctor ℚ p).map_id _
  rw [ht, hid, ← compactSupportCohomologyProperPullback_homeomorph,
    ← compactSupportCohomologyProperPullback_comp] at hc
  have hcomp : (⟨H, H.continuous⟩ : C(_, _)).comp G = ⟨U, U.continuous⟩ := by
    apply ContinuousMap.ext
    intro z
    exact H.apply_symm_apply _
  rw [← compactSupportCohomologyProperPullback_homeomorph]
  have hre {g : C(TotalSpace Z S, TotalSpace Unit F)} (hg : IsProperMap g)
      (eq : g = (⟨U, U.continuous⟩ : C(_, _))) :
      compactSupportCohomologyProperPullback ℚ g hg (p + 2 * r) a =
        compactSupportCohomologyProperPullback ℚ ⟨U, U.continuous⟩ U.isProperMap (p + 2 * r) a := by
    subst g
    rfl
  rw [hre _ hcomp] at hc
  exact (compactBaseCohomologyThomEquiv ℚ (2 * r) S o.rationalization p).symm_apply_eq.mpr hc

end IndexInterop

module

import ComplexGeometry.Surface.Inoue.Upper.Family.PatchGerm
public import ComplexGeometry.Manifold.UpperHalfPlane.UpperAtlas
public import ComplexGeometry.Surface.Inoue.Upper.Family.Patch

/-!
# Holomorphic branches of the horizontal coordinate
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I} {π : C(X, B)}

local notation "J" => (ModelWithCorners.prod 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ))

open Filter
open scoped Topology

/-- A chosen inverse on an open set of the total space. -/
structure UpperBranch (C : ModelWithCorners ℂ E I) (π : C(X, B)) where
  patch : UpperPatch C π
  lift : PartialDiffeomorph C J X (InouePlane × patch.base) ∞
  right : ∀ x ∈ lift.source, patch.p (lift x) = x

namespace UpperBranch

variable (D : UpperBranch C π)

def w (x : X) : ℂ := (D.lift x).1.val.1

theorem pos (x : X) : 0 < (D.w x).im := (D.lift x).1.property

theorem localLift {x : X} (hx : x ∈ D.lift.source) :
    ContMDiffAt C J ∞ D.lift x :=
  (D.lift.isLocalDiffeomorphAt _ _ _ hx).contMDiffAt

theorem holomorphic {x : X} (hx : x ∈ D.lift.source) :
    ContMDiffAt C 𝓘(ℂ, ℂ) ∞ D.w x :=
  contDiff_fst.contMDiff.contMDiffAt.comp x
    (contMDiff_subtypeVal.contMDiffAt.comp x (D.localLift hx).fst)

theorem nonconstant {x : X} (hx : x ∈ D.lift.source) :
    ¬ ∀ᶠ y in 𝓝 x, D.w y = D.w x := by
  let f : InouePlane × D.patch.base → ℂ := fun z ↦ z.1.val.1
  have ho : IsOpenMap f :=
    isOpenMap_fst.comp (inoueDomain.isOpen.isOpenMap_subtypeVal.comp isOpenMap_fst)
  have hc : Continuous f := (continuous_subtypeVal.comp continuous_fst).fst
  have he : map D.w (𝓝 x) = 𝓝 (D.w x) := by
    change map (f ∘ D.lift.toOpenPartialHomeomorph) (𝓝 x) = 𝓝 (f (D.lift x))
    rw [← map_map, D.lift.toOpenPartialHomeomorph.map_nhds_eq hx,
      ho.map_nhds_eq hc.continuousAt]
    rfl
  intro h
  have hh : ∀ᶠ z in 𝓝 (D.w x), z = D.w x := he ▸ (show ∀ᶠ z in map D.w (𝓝 x), z = D.w x from h)
  obtain ⟨z, hz, hn⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {D.w x}ᶜ))).exists
  exact hn hz

theorem right_germ {x : X} (hx : x ∈ D.lift.source) :
    D.patch.p ∘ D.lift =ᶠ[𝓝 x] id := by
  filter_upwards [D.lift.open_source.mem_nhds hx] with y hy
  exact D.right _ hy

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B]

theorem transition (A : UpperBranch C π) {x : X}
    (hx : x ∈ D.lift.source) (hx' : x ∈ A.lift.source) :
    ∃ g : RealUpperAffine, ∀ᶠ y in 𝓝 x, D.w y = g.act (A.w y) :=
  A.patch.affine_germ D.patch (A.localLift hx').continuousAt (D.localLift hx).continuousAt
    ((A.right_germ hx').trans (D.right_germ hx).symm)

end UpperBranch

namespace IsLocallyUpperFamily

variable (h : IsLocallyUpperFamily C π)

include h in
theorem exists_branch (x : X) : ∃ D : UpperBranch C π, x ∈ D.lift.source := by
  obtain ⟨P, hp⟩ := h (π x)
  obtain ⟨z, rfl⟩ := P.onto x hp
  exact ⟨⟨P, (P.chart z).localInverse, fun _ hu ↦ (P.chart z).localInverse_right_inv hu⟩,
    (P.chart z).localInverse_mem_source⟩

def branch (x : X) : UpperBranch C π := (h.exists_branch x).choose

theorem mem_branch (x : X) : x ∈ (h.branch x).lift.source := (h.exists_branch x).choose_spec

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B]

def atlas : UpperAtlas C X where
  domain i := (h.branch i).lift.source
  isOpen i := (h.branch i).lift.open_source
  mem := h.mem_branch
  w i := (h.branch i).w
  pos i x _ := (h.branch i).pos x
  holomorphic i _ hx := (h.branch i).holomorphic hx
  nonconstant i _ hx := (h.branch i).nonconstant hx
  transition i j _ hx hy := (h.branch i).transition (h.branch j) hx hy

end IsLocallyUpperFamily

end ComplexGeometry

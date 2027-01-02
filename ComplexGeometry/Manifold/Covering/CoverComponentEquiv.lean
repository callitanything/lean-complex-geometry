module

import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.Topology.Covering.Components.CoveringComponent
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Comparing components across two coverings

A homeomorphism over the base can be adjusted by a deck transformation
on the target to send a chosen component to any chosen component, provided
the latter projects surjectively and the group is transitive on fibers.
-/

public section

open Function Set TopologicalSpace MulAction
open scoped Manifold ContDiff Pointwise

namespace ComplexGeometry

variable {X Y B G E : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem mem_connectedComponent_homeomorph_iff (e : X ≃ₜ Y) {a : X} {b : Y}
    (ha : e a ∈ connectedComponent b) (x : X) :
    e x ∈ connectedComponent b ↔ x ∈ connectedComponent a := by
  have hc : connectedComponent (e a) = connectedComponent b := (connectedComponent_eq ha).symm
  constructor
  · intro hx
    have h := e.symm.continuous.mapsTo_connectedComponent (e a)
    have hx' : e x ∈ connectedComponent (e a) := hc.symm ▸ hx
    simpa using h hx'
  · intro hx
    have h := e.continuous.mapsTo_connectedComponent a hx
    exact hc ▸ h

variable [Group G] [MulAction G X] [ContinuousConstSMul G X]
  [MulAction G Y] [ContinuousConstSMul G Y]

theorem componentStabilizer_eq_of_equivariant_homeomorph (e : X ≃ₜ Y) {a : X} {b : Y}
    (ha : e a ∈ connectedComponent b) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    stabilizer G (connectedComponent a) = stabilizer G (connectedComponent b) := by
  ext g
  let x : connectedComponent a := ⟨a, mem_connectedComponent⟩
  let y : connectedComponent b := ⟨e a, ha⟩
  rw [mem_componentStabilizer_iff x g, mem_componentStabilizer_iff y g, ← he]
  exact (mem_connectedComponent_homeomorph_iff e ha (g • a)).symm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace B]
  [ChartedSpace E X] [ChartedSpace E Y] [ChartedSpace E B]
  [LocallyConnectedSpace X] [LocallyConnectedSpace Y]
  {p : X → B} {q : Y → B}

omit [MulAction G X] [ContinuousConstSMul G X] in
theorem exists_componentEquiv_of_homeomorph
    (hp : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ p)
    (hq : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ q)
    (hover : ∀ (g : G) y, q (g • y) = q y)
    (htrans : ∀ x y, q x = q y → ∃ g : G, g • x = y)
    (a : X) (b : Y) (hs : Surjective fun y : connectedComponent b ↦ q y)
    (e : X ≃ₜ Y) (he : ∀ x, q (e x) = p x) :
    ∃ (φ : componentOpen a ≃ₘ⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ componentOpen b) (g : G),
      (∀ x, (φ x).val = g • e x.val) ∧ (∀ x, q (φ x).val = p x.val) := by
  obtain ⟨z, hz⟩ := hs (p a)
  obtain ⟨g, hg⟩ := htrans (e a) z ((he a).trans hz.symm)
  let F : X ≃ₜ Y := e.trans (Homeomorph.smul g)
  have hFa : F a ∈ connectedComponent b := by
    change g • e a ∈ connectedComponent b
    rw [hg]
    exact z.property
  let H : componentOpen a ≃ₜ componentOpen b :=
    F.subtype (fun x ↦ (mem_connectedComponent_homeomorph_iff F hFa x).symm)
  have hcomp : (fun y : componentOpen b ↦ q y.val) ∘ H =
      (fun x : componentOpen a ↦ p x.val) := by
    funext x
    exact (hover g (e x.val)).trans (he x.val)
  have hl : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ H :=
    isLocalDiffeomorph_of_lift
      (isLocalDiffeomorph_comp hq (isLocalDiffeomorph_subtypeVal (componentOpen b)))
      (isLocalDiffeomorph_comp hp (isLocalDiffeomorph_subtypeVal (componentOpen a)))
      H.continuous hcomp
  have hinvcomp : (fun x : componentOpen a ↦ p x.val) ∘ H.symm =
      (fun y : componentOpen b ↦ q y.val) := by
    funext y
    have hh := congrFun hcomp (H.symm y)
    simpa using hh.symm
  have hinv : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ H.symm :=
    isLocalDiffeomorph_of_lift
      (isLocalDiffeomorph_comp hp (isLocalDiffeomorph_subtypeVal (componentOpen a)))
      (isLocalDiffeomorph_comp hq (isLocalDiffeomorph_subtypeVal (componentOpen b)))
      H.symm.continuous hinvcomp
  refine ⟨{ toEquiv := H.toEquiv, contMDiff_toFun := hl.contMDiff, contMDiff_invFun := hinv.contMDiff }, g, ?_, ?_⟩
  · intro x
    rfl
  · intro x
    exact (hover g (e x.val)).trans (he x.val)

end ComplexGeometry

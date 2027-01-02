module

import ComplexGeometry.LineBundle.Root.Cover.PointedLift
public import ComplexGeometry.LineBundle.Root.Component.Basic
import ComplexGeometry.LineBundle.Root.Component.Degree

/-!
# Comparing connected root covers of different exponents

Each pointed component trivializes the line and therefore lifts to the
other one. The lifts are inverse by pointed uniqueness.
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [ConnectedSpace M] (a : L.Root s hn hs)

variable [CompactSpace M] {κ : Type*} {K : LineCocycle E M κ}
  {m : ℕ} {t : (K.power m).sections} {hm : 0 < m} {ht : ∀ x, t.val x ≠ 0}
  (b : K.Root t hm ht)

/-- The exponents, frames and index types of the two presentations may differ. -/
theorem existsUnique_pointedEquiv (e : L.Iso K)
    (x : component a) (y : component b) (h : componentBase a x = componentBase b y) :
    ∃! φ : component a ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ component b,
      (∀ z, componentBase b (φ z) = componentBase a z) ∧ φ x = y := by
  let fa := (isLocalDiffeomorph_componentBase a).contMDiff
  let fb := (isLocalDiffeomorph_componentBase b).contMDiff
  have hK : (K.pullback fa).IsTrivial := (e.pullback fa).isTrivial_iff.mp (isTrivial_pullback_componentBase a)
  have hL : (L.pullback fb).IsTrivial := (e.pullback fb).isTrivial_iff.mpr (isTrivial_pullback_componentBase b)
  obtain ⟨u, ⟨hu, hpu, hux⟩, _⟩ := (existsUnique_componentLift_iff b fa x y h.symm).mpr hK
  obtain ⟨v, ⟨hv, hpv, hvy⟩, _⟩ := (existsUnique_componentLift_iff a fb y x h).mpr hL
  have huv : v ∘ u = id := by
    apply (isCoveringMap_componentBase a).eq_of_comp_eq (hv.continuous.comp hu.continuous) continuous_id ?_ x
    · simp [hux, hvy]
    · funext z
      exact (congrFun hpv (u z)).trans (congrFun hpu z)
  have hvu : u ∘ v = id := by
    apply (isCoveringMap_componentBase b).eq_of_comp_eq (hu.continuous.comp hv.continuous) continuous_id ?_ y
    · simp [hvy, hux]
    · funext z
      exact (congrFun hpu (v z)).trans (congrFun hpv z)
  let φ : component a ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ component b :=
    { toEquiv := ⟨u, v, fun z ↦ congrFun huv z, fun z ↦ congrFun hvu z⟩
      contMDiff_toFun := hu
      contMDiff_invFun := hv }
  refine ⟨φ, ⟨fun z ↦ congrFun hpu z, hux⟩, ?_⟩
  intro ψ hψ
  apply Diffeomorph.ext
  have heq : (ψ : component a → component b) = u := by
    apply (isCoveringMap_componentBase b).eq_of_comp_eq ψ.continuous hu.continuous ?_ x
    · exact hψ.2.trans hux.symm
    · funext z
      exact (hψ.1 z).trans (congrFun hpu z).symm
  intro z
  exact congrFun heq z

theorem exists_componentEquiv_of_iso (e : L.Iso K) :
    ∃ φ : component a ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ component b,
      ∀ z, componentBase b (φ z) = componentBase a z := by
  let x : component a := ⟨a, mem_connectedComponent⟩
  obtain ⟨y, hy⟩ := surjective_componentBase b (componentBase a x)
  obtain ⟨φ, hφ, _⟩ := existsUnique_pointedEquiv a b e x y hy.symm
  exact ⟨φ, hφ.1⟩

end ComplexGeometry.LineCocycle.Root

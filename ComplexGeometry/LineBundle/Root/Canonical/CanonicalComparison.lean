module

import ComplexGeometry.LineBundle.Root.Canonical.CanonicalComponent
import ComplexGeometry.LineBundle.Root.Cover.PointedEquiv
public import ComplexGeometry.Manifold.Canonical.Cover.RootComponent

/-!
# Canonical root components at arbitrary positive exponents
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalRoot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [ConnectedSpace M] [CompactSpace M]
  {n m : ℕ} {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  {t : canonicalPower E M m} {hm : 0 < m} {ht : ∀ x, t.val x ≠ 0}
  (a : CanonicalRoot s hn hs) (b : CanonicalRoot t hm ht)

theorem existsUnique_pointedEquiv
    (x : component a) (y : component b) (h : componentBase a x = componentBase b y) :
    ∃! φ : component a ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ component b,
      (∀ z, componentBase b (φ z) = componentBase a z) ∧ φ x = y := by
  have hh : a.linePoint.componentBase (a.lineComponentEquiv x) =
      b.linePoint.componentBase (b.lineComponentEquiv y) := by
    simpa using h
  obtain ⟨ψ, ⟨hψ, hxy⟩, _⟩ := LineCocycle.Root.existsUnique_pointedEquiv
    a.linePoint b.linePoint (LineCocycle.Iso.refl _) (a.lineComponentEquiv x) (b.lineComponentEquiv y) hh
  let φ := a.lineComponentEquiv.trans (ψ.trans b.lineComponentEquiv.symm)
  have hb (z : LineCocycle.Root.component b.linePoint) :
      componentBase b (b.lineComponentEquiv.symm z) = b.linePoint.componentBase z := by
    have hz := b.lineComponentEquiv_base (b.lineComponentEquiv.symm z)
    simpa using hz.symm
  have hφ : ∀ z, componentBase b (φ z) = componentBase a z := by
    intro z
    change componentBase b (b.lineComponentEquiv.symm (ψ (a.lineComponentEquiv z))) = _
    rw [hb, hψ, lineComponentEquiv_base]
  have hφx : φ x = y := by
    change b.lineComponentEquiv.symm (ψ (a.lineComponentEquiv x)) = y
    rw [hxy, b.lineComponentEquiv.symm_apply_apply]
  refine ⟨φ, ⟨hφ, hφx⟩, ?_⟩
  intro θ hθ
  apply Diffeomorph.ext
  have heq : (θ : component a → component b) = φ := by
    apply (isCoveringMap_componentBase b).eq_of_comp_eq θ.continuous φ.continuous ?_ x
    · exact hθ.2.trans hφx.symm
    · funext z
      exact (hθ.1 z).trans (hφ z).symm
  intro z
  exact congrFun heq z

/-- Only the common compact base is fixed. -/
theorem exists_componentEquiv_of_exponents :
    ∃ φ : component a ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ component b,
      ∀ z, componentBase b (φ z) = componentBase a z := by
  let x : component a := ⟨a, mem_connectedComponent⟩
  obtain ⟨y, hy⟩ := surjective_componentBase b (componentBase a x)
  obtain ⟨φ, hφ, _⟩ := existsUnique_pointedEquiv a b x y hy.symm
  exact ⟨φ, hφ.1⟩

end ComplexGeometry.CanonicalRoot

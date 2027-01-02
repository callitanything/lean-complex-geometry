module

public import ComplexGeometry.LineBundle.Root.Canonical.CanonicalRoot
import ComplexGeometry.LineBundle.Root.Component.ComponentEquiv
public import ComplexGeometry.Manifold.Canonical.Cover.RootComponent
public import ComplexGeometry.LineBundle.Root.Component.Basic
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Manifold.Covering.CoverComponentEquiv
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Comparing components of canonical covers

The chosen component is matched by the equivalence of the two total
spaces. For two frames over a compact connected base, the resulting
component covers are biholomorphic over the base.
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalRoot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- The point on the general line bundle construction corresponding to `a`. -/
abbrev linePoint : (canonicalLine E M).Root (asLineFrame s) hn (fun x ↦ hs x) := lineRootEquiv s hn hs a

/-- Match the same component in both presentations. -/
def lineComponentHomeomorph :
    component a ≃ₜ LineCocycle.Root.component a.linePoint :=
  (lineRootEquiv s hn hs).toHomeomorph.subtype
    (p := fun x ↦ x ∈ connectedComponent a) (q := fun y ↦ y ∈ connectedComponent a.linePoint)
    (by
      intro x
      exact (mem_connectedComponent_homeomorph_iff (lineRootEquiv s hn hs).toHomeomorph
        (show lineRootEquiv s hn hs a ∈ connectedComponent a.linePoint from mem_connectedComponent) x).symm
    )

/-- The restricted comparison is biholomorphic. -/
def lineComponentEquiv :
    component a ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ LineCocycle.Root.component a.linePoint where
  toEquiv := (lineComponentHomeomorph a).toEquiv
  contMDiff_toFun := by
    exact (isLocalDiffeomorph_of_lift
      (isLocalDiffeomorph_subtypeVal (LineCocycle.Root.component a.linePoint))
      (isLocalDiffeomorph_comp (lineRootEquiv s hn hs).isLocalDiffeomorph
        (isLocalDiffeomorph_subtypeVal (component a)))
      (lineComponentHomeomorph a).continuous rfl).contMDiff
  contMDiff_invFun := by
    exact (isLocalDiffeomorph_of_lift
      (isLocalDiffeomorph_subtypeVal (component a))
      (isLocalDiffeomorph_comp (lineRootEquiv s hn hs).symm.isLocalDiffeomorph
        (isLocalDiffeomorph_subtypeVal (LineCocycle.Root.component a.linePoint)))
      (lineComponentHomeomorph a).symm.continuous rfl).contMDiff

@[simp]
theorem lineComponentEquiv_base (x : component a) :
    a.linePoint.componentBase (a.lineComponentEquiv x) = componentBase a x := by
  rfl

@[simp]
theorem lineComponentEquiv_value (x : component a) :
    (a.lineComponentEquiv x).val.value = x.val.value := by
  rfl

theorem componentGroup_linePoint : a.linePoint.componentGroup = a.componentGroup := by
  exact (componentStabilizer_eq_of_equivariant_homeomorph
    (lineRootEquiv s hn hs).toHomeomorph
    (show lineRootEquiv s hn hs a ∈ connectedComponent a.linePoint from mem_connectedComponent)
    (lineRootEquiv_smul s hn hs)).symm

variable [T2Space M] [ConnectedSpace M] [CompactSpace M]
  {t : canonicalPower E M n} {ht : ∀ x, t.val x ≠ 0} (b : CanonicalRoot t hn ht)

theorem exists_componentEquiv :
    ∃ φ : component a ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ component b,
      ∀ x, componentBase b (φ x) = componentBase a x := by
  obtain ⟨φ, hφ⟩ := a.linePoint.exists_componentEquiv b.linePoint (LineCocycle.Iso.refl _)
  refine ⟨a.lineComponentEquiv.trans (φ.trans b.lineComponentEquiv.symm), ?_⟩
  intro x
  have hb (y : LineCocycle.Root.component b.linePoint) :
      componentBase b (b.lineComponentEquiv.symm y) = b.linePoint.componentBase y := by
    have hh := b.lineComponentEquiv_base (b.lineComponentEquiv.symm y)
    simpa using hh.symm
  change componentBase b (b.lineComponentEquiv.symm (φ (a.lineComponentEquiv x))) = _
  rw [hb, hφ, lineComponentEquiv_base]

theorem componentGroup_eq : componentGroup a = componentGroup b := by
  rw [← componentGroup_linePoint a, ← componentGroup_linePoint b]
  exact a.linePoint.componentGroup_eq b.linePoint (LineCocycle.Iso.refl _)

end ComplexGeometry.CanonicalRoot

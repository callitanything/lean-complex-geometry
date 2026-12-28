module

public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Root.Action
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Canonical.Cover.Unramified
public import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# The original canonical root construction as roots of a line bundle

The two structures have separate names. In corresponding preferred frames
their equations, values and the action of roots of unity agree exactly.
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.CanonicalRoot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  (s : canonicalPower E M n) (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0)

/-- Expose the presentation of the power to typeclass search. -/
abbrev asLineFrame : ((canonicalLine E M).power n).sections := ⟨s.val, s.property⟩

/-- Compare the two induced topologies in the same trivializations. -/
def lineRootHomeomorph :
    CanonicalRoot s hn hs ≃ₜ (canonicalLine E M).Root (asLineFrame s) hn (fun x ↦ hs x) where
  toFun r := ⟨r.base, r.value, r.equation⟩
  invFun r := ⟨r.base, r.value, r.equation⟩
  left_inv := by
    intro r
    cases r
    rfl
  right_inv := by
    intro r
    cases r
    rfl
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro r
    apply (LineCocycle.Root.continuousAt_iff (i := r.base) (mem_chart_source E r.base)).mpr
    exact ⟨continuous_base.continuousAt, continuousAt_coord (mem_chart_source E r.base)⟩
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro r
    apply (continuousAt_iff (p := r.base) (mem_chart_source E r.base)).mpr
    exact ⟨LineCocycle.Root.continuous_base.continuousAt,
      LineCocycle.Root.continuousAt_coord (mem_chart_source E r.base)⟩

/-- The comparison is biholomorphic over the identity of the base. -/
def lineRootEquiv :
    CanonicalRoot s hn hs ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ (canonicalLine E M).Root (asLineFrame s) hn (fun x ↦ hs x) where
  toEquiv := (lineRootHomeomorph s hn hs).toEquiv
  contMDiff_toFun := by
    exact (isLocalDiffeomorph_of_lift LineCocycle.Root.isLocalDiffeomorph_base
      isLocalDiffeomorph_base (lineRootHomeomorph s hn hs).continuous rfl).contMDiff
  contMDiff_invFun := by
    exact (isLocalDiffeomorph_of_lift isLocalDiffeomorph_base
      LineCocycle.Root.isLocalDiffeomorph_base (lineRootHomeomorph s hn hs).symm.continuous rfl).contMDiff

@[simp]
theorem lineRootEquiv_base (r : CanonicalRoot s hn hs) :
    (lineRootEquiv s hn hs r).base = r.base := by
  rfl

@[simp]
theorem lineRootEquiv_value (r : CanonicalRoot s hn hs) :
    (lineRootEquiv s hn hs r).value = r.value := by
  rfl

theorem lineRootEquiv_smul (ζ : rootsOfUnity n ℂ) (r : CanonicalRoot s hn hs) :
    lineRootEquiv s hn hs (ζ • r) = ζ • lineRootEquiv s hn hs r := by
  rfl

end ComplexGeometry.CanonicalRoot

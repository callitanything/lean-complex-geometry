module

public import ComplexGeometry.LineBundle.Root.Canonical.CanonicalRoot
public import ComplexGeometry.LineBundle.Root.Component.Basic
public import ComplexGeometry.LineBundle.Root.Equiv
public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.Manifold.Canonical.Cover.RootComponent
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Manifold.Covering.CoverComponentEquiv

/-!
# Transporting a root space to a canonical cover

An isomorphism with the canonical line can be supplied by adjunction.
Keep its specific multiplier and the induced frame. No compactness or
choice of a constant proportionality factor enters the construction.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle.Root

variable {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]
  {L : LineCocycle F X ι} {n : ℕ}
  (e : L.Iso (canonicalLine F X))
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

/-- Transport the chosen frame to the canonical line. -/
abbrev canonicalFrame (s : (L.power n).sections) : canonicalPower F X n :=
  (e.power n).sectionsEquiv s

theorem canonicalFrame_apply (x : X) :
    (canonicalFrame e s).val x = e.hom.val x ^ n * s.val x := by
  rfl

theorem canonicalFrame_ne (hs : ∀ x, s.val x ≠ 0) (x : X) :
    (canonicalFrame e s).val x ≠ 0 := by
  rw [canonicalFrame_apply]
  exact mul_ne_zero (pow_ne_zero n (e.ne_zero x)) (hs x)

/-- Compare the two covers over the base. -/
def canonicalEquiv :
    L.Root s hn hs ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ (CanonicalRoot (canonicalFrame e s) hn (canonicalFrame_ne e hs)) := by
  exact (changeEquiv e (fun _ ↦ rfl)).trans
    (CanonicalRoot.lineRootEquiv (canonicalFrame e s) hn (canonicalFrame_ne e hs)).symm

@[simp]
theorem canonicalEquiv_base (r : L.Root s hn hs) :
    (canonicalEquiv e r).base = r.base := by
  rfl

@[simp]
theorem canonicalEquiv_value (r : L.Root s hn hs) :
    (canonicalEquiv e r).value = e.hom.val r.base * r.value := by
  rfl

theorem canonicalEquiv_smul (ζ : rootsOfUnity n ℂ) (r : L.Root s hn hs) :
    canonicalEquiv e (ζ • r) = ζ • canonicalEquiv e r := by
  apply CanonicalRoot.ext
  · rfl
  · simp only [canonicalEquiv_value, base_smul, value_smul, CanonicalRoot.value_smul]
    ring

theorem componentGroup_canonicalEquiv (a : L.Root s hn hs) :
    (canonicalEquiv e a).componentGroup = a.componentGroup := by
  exact (componentStabilizer_eq_of_equivariant_homeomorph
    (canonicalEquiv e).toHomeomorph
    (show canonicalEquiv e a ∈ connectedComponent (canonicalEquiv e a) from mem_connectedComponent)
    (canonicalEquiv_smul e)).symm

end ComplexGeometry.LineCocycle.Root

module

public import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.LineBundle.Root.Change
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Equivariant biholomorphisms of root spaces

On a compact connected base one can rescale any isomorphism of the
underlying lines by a constant to match prescribed frames of equal powers.
-/

@[expose] public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [IsManifold 𝓘(ℂ, E) ∞ M]

variable {κ : Type*} {K : LineCocycle E M κ}
  {t : (K.power n).sections} {ht : ∀ x, t.val x ≠ 0}
  (e : L.Iso K) (h : ∀ x, e.hom.val x ^ n * s.val x = t.val x)

/-- A compatible change of line bundle and frame is biholomorphic. -/
def changeEquiv : L.Root s hn hs ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ K.Root t hn ht where
  toEquiv := (changeHomeomorph e h).toEquiv
  contMDiff_toFun := by
      exact (isLocalDiffeomorph_of_lift isLocalDiffeomorph_base isLocalDiffeomorph_base
      (continuous_change e h) rfl).contMDiff
  contMDiff_invFun := by
      exact (isLocalDiffeomorph_of_lift isLocalDiffeomorph_base isLocalDiffeomorph_base
      (continuous_change e.symm (change_reverse e h)) rfl).contMDiff

@[simp]
theorem changeEquiv_base (r : L.Root s hn hs) :
    (changeEquiv (ht := ht) e h r).base = r.base := by
  rfl

@[simp]
theorem changeEquiv_value (r : L.Root s hn hs) :
    (changeEquiv (ht := ht) e h r).value = e.hom.val r.base * r.value := by
  rfl

theorem changeEquiv_smul (ζ : rootsOfUnity n ℂ) (r : L.Root s hn hs) :
    changeEquiv (ht := ht) e h (ζ • r) = ζ • changeEquiv (ht := ht) e h r := by
  exact changeHomeomorph_smul e h ζ r

variable [CompactSpace M] [ConnectedSpace M]

include e in
theorem exists_rescaling (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0) (ht : ∀ x, t.val x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, (c * e.hom.val x) ^ n * s.val x = t.val x := by
  let v : (K.power n).sections := (e.power n).sectionsEquiv s
  have hv : ∀ x, v.val x ≠ 0 := by
    intro x
    change e.hom.val x ^ (n : ℤ) * s.val x ≠ 0
    exact mul_ne_zero (zpow_ne_zero _ (e.ne_zero x)) (hs x)
  obtain ⟨d, hd⟩ := proportional_to_frame t v hv
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hd0 : d ≠ 0 := by
    intro hz
    have he := congrFun (congrArg Subtype.val hd) x₀
    change d * v.val x₀ = t.val x₀ at he
    rw [hz, zero_mul] at he
    exact ht x₀ he.symm
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq d hn
  have hc0 : c ≠ 0 := by
    intro hz
    apply hd0
    rw [← hc, hz, zero_pow hn.ne']
  refine ⟨c, hc0, ?_⟩
  intro x
  have he := congrFun (congrArg Subtype.val hd) x
  change d * (e.hom.val x ^ (n : ℤ) * s.val x) = t.val x at he
  simpa [mul_pow, hc, zpow_natCast, mul_assoc] using he

include e in
theorem exists_changeEquiv (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0) (ht : ∀ x, t.val x ≠ 0) :
    ∃ φ : L.Root s hn hs ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ K.Root t hn ht,
      (∀ r, (φ r).base = r.base) ∧ (∀ (ζ : rootsOfUnity n ℂ) r, φ (ζ • r) = ζ • φ r) := by
  obtain ⟨c, hc, he⟩ := exists_rescaling e hn hs ht
  let e' : L.Iso K := ⟨c • e.hom, fun x ↦ by
    change c * e.hom.val x ≠ 0
    exact mul_ne_zero hc (e.ne_zero x)⟩
  have he' : ∀ x, e'.hom.val x ^ n * s.val x = t.val x := he
  exact ⟨changeEquiv e' he', fun _ ↦ rfl, fun ζ r ↦ changeEquiv_smul e' he' ζ r⟩

end ComplexGeometry.LineCocycle.Root

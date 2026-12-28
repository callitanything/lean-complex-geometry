module

public import ComplexGeometry.Manifold.Function.Basic
public import ComplexGeometry.Manifold.Canonical.Section.PowerOperations
public import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Holomorphic functions acting on integral canonical powers

The action multiplies a section by a scalar function in every preferred
chart. Degree zero recovers the ring of holomorphic functions as a module
over itself.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

section Zero

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem mem_canonicalPower_zero_iff {f : X → ℂ} :
    f ∈ canonicalPower E X 0 ↔ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f := by
  have hc : ∀ p, powerCoeff E 0 f p = f := by
    intro p
    funext x
    simp [powerCoeff]
  simp only [mem_canonicalPower_iff, hc]
  constructor
  · intro h x
    exact (h x x (mem_chart_source E x)).contMDiffAt
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  · intro h p
    exact h.contMDiffOn

end Zero

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {m : ℤ}

theorem holomorphic_smul_mem_canonicalPower (g : HolomorphicFunction E M)
    (s : canonicalPower E M m) :
    (fun x ↦ g x * s.val x) ∈ canonicalPower E M m := by
  change (g : M → ℂ) * s.val ∈ canonicalPower E M m
  simpa using mul_mem_canonicalPower (mem_canonicalPower_zero_iff.mpr g.contMDiff) s.property

instance canonicalPowerHolomorphicSMul :
    SMul (HolomorphicFunction E M) (canonicalPower E M m) :=
  ⟨fun g s ↦ ⟨_, holomorphic_smul_mem_canonicalPower g s⟩⟩

@[simp]
theorem canonicalPower_holomorphic_smul_apply (g : HolomorphicFunction E M)
    (s : canonicalPower E M m) (x : M) : (g • s).val x = g x * s.val x := by
  rfl

instance canonicalPowerHolomorphicModule :
    Module (HolomorphicFunction E M) (canonicalPower E M m) := by
  apply Module.ofMinimalAxioms
  · intro g s t
    apply Subtype.ext
    funext x
    change g x * (s.val x + t.val x) = g x * s.val x + g x * t.val x
    ring
  · intro g h s
    apply Subtype.ext
    funext x
    change (g x + h x) * s.val x = g x * s.val x + h x * s.val x
    ring
  · intro g h s
    apply Subtype.ext
    funext x
    change (g x * h x) * s.val x = g x * (h x * s.val x)
    ring
  · intro s
    apply Subtype.ext
    funext x
    change 1 * s.val x = s.val x
    simp

instance canonicalPowerHolomorphicTower :
    IsScalarTower ℂ (HolomorphicFunction E M) (canonicalPower E M m) := by
  constructor
  intro c g s
  apply Subtype.ext
  funext x
  change (c * g x) * s.val x = c * (g x * s.val x)
  ring

/-- Evaluation in degree zero forgets the preferred charts. -/
def canonicalPowerZeroEquiv (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    canonicalPower E M 0 ≃ₗ[HolomorphicFunction E M] HolomorphicFunction E M where
  toFun s := ⟨s.val, mem_canonicalPower_zero_iff.mp s.property⟩
  invFun g := ⟨g, mem_canonicalPower_zero_iff.mpr g.contMDiff⟩
  left_inv := by
    intro s
    rfl
  right_inv := by
    intro g
    rfl
  map_add' := by
    intro s t
    ext x
    rfl
  map_smul' := by
    intro g s
    ext x
    rfl

@[simp]
theorem canonicalPowerZeroEquiv_apply (s : canonicalPower E M 0) (x : M) :
    canonicalPowerZeroEquiv E M s x = s.val x := by
  rfl

@[simp]
theorem canonicalPowerZeroEquiv_symm_apply (g : HolomorphicFunction E M) (x : M) :
    ((canonicalPowerZeroEquiv E M).symm g).val x = g x := by
  rfl

variable [FiniteDimensional ℂ E] {U V : Opens M}

theorem canonicalPowerRestrict_smul (h : U ≤ V) (g : HolomorphicFunction E V)
    (s : canonicalPower E V m) :
    canonicalPowerRestrict h m (g • s) =
      holomorphicRestrict h g • canonicalPowerRestrict h m s := by
  apply Subtype.ext
  funext x
  rfl

theorem canonicalPowerZeroEquiv_restrict (h : U ≤ V) (s : canonicalPower E V 0) :
    canonicalPowerZeroEquiv E U (canonicalPowerRestrict h 0 s) =
      holomorphicRestrict h (canonicalPowerZeroEquiv E V s) := by
  ext x
  rfl

end ComplexGeometry

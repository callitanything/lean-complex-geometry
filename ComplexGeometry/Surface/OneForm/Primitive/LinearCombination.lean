module

public import ComplexGeometry.Surface.OneForm.Primitive.CriticalLocus
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
public import ComplexGeometry.Manifold.Germ.ScalarGerm
public import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# Local primitives of period forms and their linear combinations
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open IsManifold TopologicalSpace
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x : X} {f g : X → ℂ}

open holomorphicGerms

/-- Holomorphic primitives in a neighbourhood of each point. No choice of
lattice, global branches or common domain is part of the condition. -/
@[expose] def HasLocalPrimitives (α : holomorphicOneForms E X) : Prop :=
  ∀ x : X, ∃ u : X → ℂ, ∀ᶠ y in 𝓝 x,
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u y ∧ α.val y = mvfderiv 𝓘(ℂ,E) u y

variable {α β : holomorphicOneForms E X}

omit [FiniteDimensional ℂ E]

theorem period_hasLocalPrimitives {J : Type} {A : Submodule ℤ (J → ℂ)}
    (D : LatticePrimitives E X A) (j : J) : HasLocalPrimitives (D.forms j) := by
  intro x
  refine ⟨fun y ↦ D.lift x y j, ?_⟩
  filter_upwards [(D.domain x).isOpen.mem_nhds (D.centre x)] with y hy
  exact ⟨D.holomorphic _ _ _ hy, D.differential _ _ _ hy⟩

theorem HasLocalPrimitives.add (h : HasLocalPrimitives α) (k : HasLocalPrimitives β) :
    HasLocalPrimitives (α + β) := by
  intro x
  obtain ⟨u,hu⟩ := h x
  obtain ⟨v,hv⟩ := k x
  refine ⟨u + v, ?_⟩
  filter_upwards [hu,hv] with y hy hz
  refine ⟨hy.1.add hz.1, ?_⟩
  change α.val y + β.val y = _
  rw [hy.2, hz.2, mvfderiv_add (hy.1.mdifferentiableAt (by simp)) (hz.1.mdifferentiableAt (by simp))]
  rfl

theorem HasLocalPrimitives.smul (h : HasLocalPrimitives α) (z : ℂ) :
    HasLocalPrimitives (z • α) := by
  intro x
  obtain ⟨u,hu⟩ := h x
  refine ⟨z • u, ?_⟩
  filter_upwards [hu] with y hy
  refine ⟨hy.1.const_smul z, ?_⟩
  change z • α.val y = _
  rw [hy.2, mvfderiv_const_smul]
  rfl

end ComplexGeometry.SurfaceIndex

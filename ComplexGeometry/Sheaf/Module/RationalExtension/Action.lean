module

public import ComplexGeometry.Sheaf.Module.RationalExtension.Sections
public import Mathlib.Algebra.Module.MinimalAxioms
public import ComplexGeometry.Manifold.Function.Basic

/-!
# Scalar multiplication of triangular sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

variable (s : T.sections E V)

theorem smul_mem_sections (g : HolomorphicFunction E V) :
    (fun p ↦ g p • s.val p) ∈ T.sections E V := by
  intro p
  refine ⟨(g.contMDiff p).mul (s.property p).1,fun i hi ↦ ?_⟩
  have h : T.first (fun p ↦ g p • s.val p) i = fun p ↦ g p * T.first s.val i p := by
    funext y
    simp [first]
    ring
  rw [h]
  exact (g.contMDiff p).mul ((s.property p).2 i hi)

instance sectionsSMul : SMul (HolomorphicFunction E V) (T.sections E V) :=
  ⟨fun g s ↦ ⟨_,T.smul_mem_sections s g⟩⟩

theorem smul_apply (g : HolomorphicFunction E V) (p : V) :
    (g • s).val p = g p • s.val p := rfl

instance sectionsModule : Module (HolomorphicFunction E V) (T.sections E V) := by
  apply Module.ofMinimalAxioms
  · intro g s t
    apply Subtype.ext
    funext p
    exact smul_add (g p) (s.val p) (t.val p)
  · intro g h s
    apply Subtype.ext
    funext p
    exact add_smul (g p) (h p) (s.val p)
  · intro g h s
    apply Subtype.ext
    funext p
    exact mul_smul (g p) (h p) (s.val p)
  · intro s
    apply Subtype.ext
    funext p
    exact one_smul ℂ (s.val p)

end ComplexGeometry.RationalExtension

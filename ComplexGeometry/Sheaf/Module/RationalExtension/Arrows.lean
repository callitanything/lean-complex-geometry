module

public import ComplexGeometry.Sheaf.Module.RationalExtension.PairFormulas
public import ComplexGeometry.Sheaf.Module.RationalExtension.Sheaf

/-!
# The two arrows of the triangular extension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Opposite

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

def axis (g : HolomorphicFunction E V) : T.sections E V :=
  ⟨fun p ↦ (g p, 0), by
    intro p
    refine ⟨contMDiffAt_const,fun i _ ↦ ?_⟩
    have h : T.first (fun p ↦ (g p, 0)) i = g := by
      funext y
      simp [first]
    rw [h]
    exact g.contMDiff p⟩

def axisLinear : HolomorphicFunction E V →ₗ[HolomorphicFunction E V] T.sections E V where
  toFun g := T.axis g
  map_add' g h := by
    apply Subtype.ext
    funext p
    exact Prod.ext rfl (add_zero (0 : ℂ)).symm
  map_smul' g h := by
    apply Subtype.ext
    funext p
    exact Prod.ext rfl (mul_zero (g p)).symm

def secondLinear : T.sections E V →ₗ[HolomorphicFunction E V] HolomorphicFunction E V where
  toFun s := T.secondFunction s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (E)

/-- The first coordinate line is invariant under all changes of frame. -/
def inclusion : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ T.moduleSheaf E where
  val :=
    { app := fun V ↦ ModuleCat.ofHom
        (X := (SheafOfModules.unit (holomorphicStructureSheaf E X)).val.obj V) (Y := (T.moduleSheaf E).val.obj V)
        (T.axisLinear (E := E) (V := unop V))
      naturality := by intro V W f; rfl }

/-- The second coordinate is independent of the frame. -/
def projection : T.moduleSheaf E ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X) where
  val :=
    { app := fun V ↦ ModuleCat.ofHom
        (X := (T.moduleSheaf E).val.obj V) (Y := (SheafOfModules.unit (holomorphicStructureSheaf E X)).val.obj V)
        (T.secondLinear (E := E) (V := unop V))
      naturality := by intro V W f; rfl }

end ComplexGeometry.RationalExtension

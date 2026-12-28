module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstSyzygy

/-!
# The cycles of a left exact functor on the first two differentials
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

namespace DirectImage

variable {C : Type*} [Category C] [Abelian C] {F : C}
  (J : InjectiveResolution F)
  {D : Type*} [Category D] [Abelian D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

abbrev firstComplex :=
  (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).sc' 0 1 2)

omit [PreservesFiniteLimits G] in
theorem map_cycles_zero :
    G.map (J.cocomplex.sc' 0 1 2).iCycles ≫ (firstComplex J G).g = 0 := by
  change G.map (J.cocomplex.sc' 0 1 2).iCycles ≫ G.map (J.cocomplex.sc' 0 1 2).g = 0
  rw [← G.map_comp, ShortComplex.iCycles_g, Functor.map_zero]

def firstCyclesMap : G.obj (firstCycles J) ⟶ (firstComplex J G).cycles :=
  (firstComplex J G).liftCycles _ (map_cycles_zero J G)

omit [PreservesFiniteLimits G] in
theorem toFirstCycles_map :
    G.map (toFirstCycles J) ≫ firstCyclesMap J G = (firstComplex J G).toCycles := by
  apply (cancel_mono (firstComplex J G).iCycles).1
  rw [Category.assoc, firstCyclesMap, ShortComplex.liftCycles_i, ← G.map_comp,
    ShortComplex.toCycles_i, ShortComplex.toCycles_i]
  rfl

theorem isIso_firstCyclesMap : IsIso (firstCyclesMap J G) := by
  let T := J.cocomplex.sc' 0 1 2
  have hk := KernelFork.mapIsLimit _ T.cyclesIsKernel G
  let inv : (firstComplex J G).cycles ⟶ G.obj (firstCycles J) :=
    hk.lift (KernelFork.ofι (firstComplex J G).iCycles (firstComplex J G).iCycles_g)
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply (cancel_mono (G.map T.iCycles)).1
    rw [Category.assoc]
    have hi : inv ≫ G.map T.iCycles = (firstComplex J G).iCycles := by
      exact Fork.IsLimit.lift_ι hk
    rw [hi, firstCyclesMap, ShortComplex.liftCycles_i, Category.id_comp]
  · apply (cancel_mono (firstComplex J G).iCycles).1
    rw [Category.assoc, firstCyclesMap, ShortComplex.liftCycles_i]
    have hi : inv ≫ G.map T.iCycles = (firstComplex J G).iCycles := by
      exact Fork.IsLimit.lift_ι hk
    simpa [T] using hi

end DirectImage

end ComplexGeometry

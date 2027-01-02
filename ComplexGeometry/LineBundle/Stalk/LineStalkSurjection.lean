module

import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule
public import ComplexGeometry.LineBundle.Stalk.LineStalk
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Stalk.LineStalkScalars
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction

/-!
# Detecting surjectivity on a line stalk by one section value
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite holomorphicGerms
open scoped moduleStalk

namespace LineCocycle

variable {E ι : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : LineCocycle E X ι} {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (f : A ⟶ L.moduleSheaf) (x : X)

theorem surjective_stalkMap_iff_exists_unit :
    Surjective (moduleStalkMap x f) ↔
      ∃ v : moduleStalk A x, IsUnit (L.stalkEquiv x (moduleStalkMap x f v)) := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h ((L.stalkEquiv x).symm 1)
    exact ⟨v,by rw [hv,LinearEquiv.apply_symm_apply]; exact isUnit_one⟩
  · rintro ⟨v,hv⟩ w
    obtain ⟨u,hu⟩ := (show L.stalkEquiv x (moduleStalkMap x f v) ∣ L.stalkEquiv x w from hv.dvd)
    refine ⟨u • v,(L.stalkEquiv x).injective ?_⟩
    rw [moduleStalkMap_smul,stalkEquiv_smul,hu,mul_comm]

theorem surjective_stalkMap_iff_exists_ne_zero_app :
    Surjective (moduleStalkMap x f) ↔
      ∃ (U : Opens X) (hx : x ∈ U) (s : A.val.obj (op U)),
        (show L.sectionsOn U from f.val.app (op U) s).val ⟨x,hx⟩ ≠ 0 := by
  rw [surjective_stalkMap_iff_exists_unit]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨U,_,hx,s,rfl⟩ := exists_moduleGerm v (Opens.mem_top x)
    rw [holomorphicGerms.isUnit_iff,moduleStalkMap_germ,
      value_stalkEquiv_moduleGerm L hx (f.val.app (op U) s)] at hv
    exact ⟨U,hx,s,hv⟩
  · rintro ⟨U,hx,s,hs⟩
    refine ⟨moduleGerm A hx s,?_⟩
    rw [holomorphicGerms.isUnit_iff,moduleStalkMap_germ,
      value_stalkEquiv_moduleGerm L hx (f.val.app (op U) s)]
    exact hs

theorem isOpen_surjective_stalkMap :
    IsOpen {y | Surjective (moduleStalkMap y f)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨U,h,u,hu⟩ := (surjective_stalkMap_iff_exists_ne_zero_app f y).mp hy
  let s : L.sectionsOn U := f.val.app (op U) u
  have ho := U.isOpen.isOpenMap_subtypeVal _ ((L.restrict U).isOpen_nonzero s)
  apply mem_of_superset (ho.mem_nhds (show y ∈ Subtype.val '' {z | s.val z ≠ 0} from
    ⟨⟨y,h⟩,hu,rfl⟩))
  rintro _ ⟨z,hz,rfl⟩
  exact (surjective_stalkMap_iff_exists_ne_zero_app f z.val).mpr ⟨U,z.property,u,hz⟩

end LineCocycle

end ComplexGeometry

module

import ComplexGeometry.Sheaf.Open.Restriction.ZeroOn
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberImageSupport
import ComplexGeometry.Manifold.Chart.ChartCovers
public import Oka.OpenDirect
public import Oka.OpenAtlas
public import Oka.GrauertVanishing
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk

/-!
# A common upper bound for higher direct images near a point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Oka Oka.Grauert
open scoped Oka.Transfer

variable {E F : Type*} {X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y] [T2Space Y]

/-- A neighborhood and degree bound which work simultaneously for all
coherent modules, without global countability assumptions. -/
theorem exists_higherDirectImage_bound (hpr : IsProperMap p) (y : Y) :
    ∃ (W : Opens Y) (n : ℕ), y ∈ W ∧
      ∀ A : SheafOfModules.{0} (holomorphicStructureSheaf E X), IsCoherent A →
      ∀ q : ℕ, n ≤ q → ∀ z ∈ W, Subsingleton (moduleStalk (higherDirectImage hp A q) z) := by
  let := ChartedSpace.locallyCompactSpace E X
  let := ChartedSpace.locallyCompactSpace F Y
  let π : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom ⟨p,hp.continuous⟩
  let g := holomorphicFunctionsMap hp
  obtain ⟨V,_,hy,hs⟩ := exists_secondCountable_open F (Opens.mem_top y)
  let := V.isOpen.locallyCompactSpace
  let := (Transfer.pre π V).isOpen.locallyCompactSpace
  have hπ : IsProperMap (Locality.part π V) :=
    Locality.sub_proper (f := π) hpr V
  let := secondCountable_of_properMap E hπ
  let a := Locality.sub_atlas (holomorphicFunctions_atlas E X) (Transfer.pre π V)
  let b := Locality.sub_atlas (holomorphicFunctions_atlas F Y) V
  obtain ⟨C⟩ := pairCover a hπ (⟨y,hy⟩ : V)
  refine ⟨Stein.Open.up V C.base,max 1 C.s.card,
    (Stein.Open.up_mem V (⟨y,hy⟩ : V)).mpr C.mem,?_⟩
  intro A hA q hq z hz
  refine subsingleton_moduleStalk_of_notMem_support z (fun he ↦
    he ⟨_,hz,zeroOn_up_of_restrict (ZeroOn.iso (Locality.open_base_change g.ringMap V A q) ?_)⟩)
  exact C.zeroOn (Locality.sub_map g V) b (Stein.Open.coherent _ hA)
    (q := q) (by omega) (by omega)

end ComplexGeometry

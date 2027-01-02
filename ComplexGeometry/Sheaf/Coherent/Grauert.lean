module

public import ComplexGeometry.Sheaf.Coherent.Basic
import ComplexGeometry.Manifold.Chart.ChartCovers
import Oka.OpenDirect
import Oka.OpenAtlas
public import Oka.GrauertTheorem
public import Oka.GrauertDegreeZero
public import ComplexGeometry.Sheaf.Function.HolomorphicAtlas

/-!
# Higher direct images of coherent modules on complex manifolds

Use the existing morphism of structure sheaves and the right derived
functors of the corresponding pushforward of modules. In degree zero
the result applies to the ordinary pushforward itself.

The source and target lie in `Type` as in the pushforward of module sheaves.
Properness enters the coherence theorem for a holomorphic map between Hausdorff
complex manifolds with finite-dimensional chart models.
-/

public noncomputable section

open CategoryTheory TopologicalSpace Oka
open scoped Manifold ContDiff Oka.Transfer

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M N : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] {f : M → N}
  (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f)
  (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))

instance holomorphicPushforward_additive : (holomorphicPushforward hf).Additive :=
  Transfer.direct_additive (holomorphicFunctionsMap hf).ringMap

/-- The degree-`q` right derived functor of direct image along `f`, applied to `A`. -/
abbrev higherDirectImage (q : ℕ) : SheafOfModules.{0} (holomorphicStructureSheaf F N) :=
  ((holomorphicPushforward hf).rightDerived q).obj A

/-- The zeroth right derived functor agrees with the ordinary direct image.
The forward map sends sections of the higher direct image to sections of the pushforward. -/
@[expose] def higherDirectImageZeroIso :
    higherDirectImage hf A 0 ≅ (holomorphicPushforward hf).obj A :=
  Grauert.zeroth (holomorphicFunctionsMap hf).ringMap A

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ N] [T2Space N]
  {A}

/-- Grauert's direct image theorem, in all degrees. -/
theorem IsCoherent.higherDirectImage (hA : IsCoherent A) (hp : IsProperMap f) (q : ℕ) :
    IsCoherent (higherDirectImage hf A q) := by
  let := ChartedSpace.locallyCompactSpace E M
  let := ChartedSpace.locallyCompactSpace F N
  let π : TopCat.of M ⟶ TopCat.of N := TopCat.ofHom ⟨f,hf.continuous⟩
  let g := holomorphicFunctionsMap hf
  apply Grauert.coherent_of_basis
  intro p U hu
  obtain ⟨V,hV,hpV,hs⟩ := exists_secondCountable_open F hu
  let := V.isOpen.locallyCompactSpace
  let := (Transfer.pre π V).isOpen.locallyCompactSpace
  have hπ : IsProperMap (Grauert.Locality.part π V) :=
    Grauert.Locality.sub_proper (f := π) hp V
  let := secondCountable_of_properMap E hπ
  refine ⟨V,hV,hpV,?_⟩
  apply Transfer.coherent_via_iso (Grauert.Locality.open_base_change g.ringMap V A q)
  exact Grauert.proper_coherent (Grauert.Locality.sub_map g V)
    (Grauert.Locality.sub_atlas (holomorphicFunctions_atlas E M) _)
    (Grauert.Locality.sub_atlas (holomorphicFunctions_atlas F N) V) hπ
    (Stein.Open.coherent _ hA) q

theorem IsCoherent.directImage (hA : IsCoherent A) (hp : IsProperMap f) :
    IsCoherent ((holomorphicPushforward hf).obj A) :=
  (hA.higherDirectImage hf hp 0).of_iso (higherDirectImageZeroIso hf A)

variable {ι : Type*} (L : LineCocycle E M ι)

theorem LineCocycle.isCoherent_directImage (hp : IsProperMap f) :
    IsCoherent ((holomorphicPushforward hf).obj L.moduleSheaf) :=
  L.isCoherent.directImage hf hp

theorem LineCocycle.isFiniteType_directImage (hp : IsProperMap f) :
    ((holomorphicPushforward hf).obj L.moduleSheaf).IsFiniteType :=
  (L.isCoherent_directImage hf hp).isFiniteType

theorem isFiniteType_directImage_canonicalPower (hp : IsProperMap f) (m : ℤ) :
    ((holomorphicPushforward hf).obj (canonicalPowerModule E M m)).IsFiniteType :=
  ((isCoherent_canonicalPower (M := M) (E := E) m).directImage hf hp).isFiniteType

end ComplexGeometry

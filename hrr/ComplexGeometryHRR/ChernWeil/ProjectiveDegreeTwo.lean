module

public import AtiyahSinger.Topology.HermitianProjectiveCohomology
public import AtiyahSinger.Topology.ProjectiveStableDegreeDetection
public import AtiyahSinger.Topology.ProjectiveDegreeTwoDetection
public import AtiyahSinger.Topology.SingularCohomologyUnits
public import AtiyahSinger.Topology.CohomologyPowerNaturality
public import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Degree two cohomology of projective space

The first Chern class of the tautological line spans the degree two cohomology of a projective
space, with coefficients in every commutative ring.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open CategoryTheory HomologicalComplex AtiyahSinger AtiyahSinger.ComplexBundle
open AtiyahSinger.ComplexBundle.HermitianProjectiveSpace

variable (R : Type) [CommRing R] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

theorem pullback_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (k : ℕ) (x : singularCohomology R Z k) :
    singularCohomologyPullback R f k (singularCohomologyPullback R g k x) =
      singularCohomologyPullback R (g.comp f) k x :=
  congrArg (fun F ↦ F x)
    ((singularCohomologyFunctor R k).map_comp (TopCat.ofHom g).op (TopCat.ofHom f).op).symm

theorem pullback_id_apply {X : Type} [TopologicalSpace X] (k : ℕ) (x : singularCohomology R X k) :
    singularCohomologyPullback R (ContinuousMap.id X) k x = x :=
  congrArg (fun F ↦ F x) ((singularCohomologyFunctor R k).map_id _)

theorem exists_cocycleClass {X : Type} [TopologicalSpace X] (k : ℕ)
    (x : singularCohomology R X k) :
    ∃ c : singularCocycles R X k, singularCocycleClass R X k c = x := by
  let C := singularCochains R X
  obtain ⟨c, hc⟩ := (C.sc k).moduleCatToCycles.range.mkQ_surjective
    ((C.sc k).moduleCatHomologyIso.hom x)
  refine ⟨c, ?_⟩
  change (C.sc k).moduleCatHomologyIso.inv ((C.sc k).moduleCatToCycles.range.mkQ c) = x
  rw [hc, Iso.hom_inv_id_apply]

local notation "ℙV" => HermitianProjectiveSpace V InnerProductSpace.toCore

set_option maxHeartbeats 1000000 in
-- The truncated comparison carries the degree identifications of the borrowed statement.
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The two term decomposition over a point. -/
theorem two_term_bijective (hV : 2 ≤ Module.finrank ℂ V) :
    Function.Bijective (fun v : singularCohomology R PUnit 2 × singularCohomology R PUnit 0 ↦
      singularCohomologyPullback R (ContinuousMap.fst : C(PUnit × ℙV, PUnit)) 2 v.1 +
        singularCohomologyCup R (PUnit × ℙV) 0 2
          (singularCohomologyPullback R (ContinuousMap.fst : C(PUnit × ℙV, PUnit)) 0 v.2)
          (singularCohomologyPullback R (ContinuousMap.snd : C(PUnit × ℙV, ℙV)) 2
            (singularCohomologyChangeCoefficients R ℙV 2 (tautologicalChernRoot V)))) := by
  choose c hc using fun i : ULift.{0} (Fin (Module.finrank ℂ V)) ↦
    exists_cocycleClass R (2 * i.down.val)
      (singularCohomologyPullback R (ContinuousMap.snd : C(PUnit × ℙV, ℙV)) (2 * i.down.val)
        (singularCohomologyDegreeTwoPow R ℙV
          (singularCohomologyChangeCoefficients R ℙV 2 (tautologicalChernRoot V)) i.down.val))
  have hLH := homologyMap_hermitianProjectiveProdLerayHirsch_bijective R PUnit V _ rfl c hc (2 * 1)
  exact singularCohomology_two_term_bijective_of_powerCombination R _ _
    (singularCohomologyPowerCombination_truncated_bijective_of_lerayHirsch R _ _ _ 1 hV c
      (fun i ↦ (hc i).trans (singularCohomologyPullback_degreeTwoPow R _ _ _)) hLH)

/-- Degree two classes on projective space are multiples of the tautological class. -/
theorem exists_smul_tautological (hV : 2 ≤ Module.finrank ℂ V) (a : singularCohomology R ℙV 2) :
    ∃ z : R, a = z • singularCohomologyChangeCoefficients R ℙV 2 (tautologicalChernRoot V) := by
  let t := singularCohomologyChangeCoefficients R ℙV 2 (tautologicalChernRoot V)
  let s : C(PUnit × ℙV, ℙV) := ContinuousMap.snd
  obtain ⟨⟨b, z⟩, hz⟩ := (two_term_bijective R V hV).surjective (singularCohomologyPullback R s 2 a)
  have hb0 : b = 0 := by
    have h := TauCeti.isZero_singularCohomology_point (singularCoefficient R) R
      (singularCoefficient R) (TopCat.of PUnit) two_ne_zero
    exact (ModuleCat.subsingleton_of_isZero h).elim _ _
  obtain ⟨z, rfl⟩ := (singularCohomologyOne_point_generator R).surjective z
  refine ⟨z, ?_⟩
  let j : C(ℙV, PUnit × ℙV) := ⟨fun q ↦ (PUnit.unit, q), by fun_prop⟩
  have hid (x : singularCohomology R ℙV 2) :
      singularCohomologyPullback R j 2 (singularCohomologyPullback R s 2 x) = x :=
    (pullback_comp_apply R j s 2 x).trans (pullback_id_apply R 2 x)
  have h := congrArg (singularCohomologyPullback R j 2) hz
  rw [hid] at h
  rw [← h, hb0]
  simp only [map_zero, zero_add, map_smul, singularCohomologyPullback_one, LinearMap.smul_apply]
  refine congrArg (z • ·) ?_
  have ho := singularCohomologyOne_cup R (PUnit × ℙV) 2 (singularCohomologyPullback R s 2 t)
  exact (congrArg (singularCohomologyPullback R j 2) ho).trans (hid t)

section ComplexClass

variable {X : Type} [TopologicalSpace X]

/-- The image of an integral class in cohomology with complex coefficients. -/
def complexClass {n : ℕ} (a : singularCohomology ℤ X n) : singularCohomology ℂ X n :=
  singularCohomologyChangeCoefficients ℂ X n a

theorem complexClass_add {n : ℕ} (a b : singularCohomology ℤ X n) :
    complexClass (a + b) = complexClass a + complexClass b :=
  (singularCohomologyChangeCoefficients ℂ X n).hom.map_add a b

theorem complexClass_pullback {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) {n : ℕ}
    (a : singularCohomology ℤ Y n) : complexClass (singularCohomologyPullback ℤ f n a) =
      singularCohomologyPullback ℂ f n (complexClass a) :=
  singularCohomologyChangeCoefficients_naturality ℂ f n a

end ComplexClass

end IndexInterop.ChernWeil

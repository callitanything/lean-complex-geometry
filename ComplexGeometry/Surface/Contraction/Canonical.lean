module

import ComplexGeometry.Surface.Contraction.Outside
import ComplexGeometry.Manifold.Modification.FiniteCenterCanonical
public import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Surface.Contraction.Manifold
import ComplexGeometry.Surface.Blowup.Canonical.Exceptional
import ComplexGeometry.Surface.Blowup.Canonical.Modification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Contraction and blow-up as modifications with finite center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ}

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]


theorem PointBlowup.isModificationOffFinite (e : E ≃L[ℂ] ℂ × ℂ) (a : X) :
    IsModificationOffFinite E (blowdown e a) :=
  ⟨contMDiff_blowdown e a,isProperMap_blowdown e a,surjective_blowdown e a,
   {a},lift e a,finite_singleton a,isLocalDiffeomorphOn_lift e a,fun _ _ ↦ rfl,
   fun _ hp ↦ PointReplacement.lift_base hp,dense_image_lift e a⟩

namespace Contraction

variable (D : Contraction e i)

theorem isModificationOffFinite : IsModificationOffFinite E D.project :=
  ⟨D.holomorphic,D.proper,D.surjective,{D.center},D.rep,finite_singleton _,
   D.isLocalDiffeomorphOn_rep,fun y _ ↦ D.project_rep y,
   fun _ h ↦ D.rep_project (mt D.project_eq_center.mpr h),D.dense_image_rep⟩

variable [FiniteDimensional ℂ E]

theorem pluricanonicalPullback_bijective (n : ℕ) :
    Bijective (pluricanonicalPullback D.holomorphic n) :=
  D.isModificationOffFinite.pluricanonicalPullback_bijective (finrank_eq_two e).ge n

theorem canonicalRingPullback_bijective :
    Bijective (canonicalRingPullback D.holomorphic) :=
  D.isModificationOffFinite.canonicalRingPullback_bijective (finrank_eq_two e).ge

theorem plurigenus_eq (n : ℕ) :
    plurigenus E X n = plurigenus E D.Space n :=
  D.isModificationOffFinite.plurigenus_eq (finrank_eq_two e).ge n

theorem kodairaDimension_eq :
    kodairaDimension E X = kodairaDimension E D.Space :=
  D.isModificationOffFinite.kodairaDimension_eq (finrank_eq_two e).ge

end Contraction

end ComplexGeometry

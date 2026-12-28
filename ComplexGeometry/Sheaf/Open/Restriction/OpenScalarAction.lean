module

public import ComplexGeometry.Algebra.Homological.Boundary.DerivedScalar
public import Oka.OpenDirect

/-!
# Scalar multiplication on modules over a restricted ring
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {L M N : SheafOfModules.{0} A}

variable (hA : ∀ (V : Opens X) (a b : Coeff A V), a * b = b * a)
  (hR : ∀ (V : Opens Y) (a b : Coeff R V), a * b = b * a)

def scalar (U : Opens X) (a : Coeff A U) :
    𝟭 (SheafOfModules.{0} (ring U A)) ⟶ 𝟭 _ where
  app P := {
    val := {
      app V := ModuleCat.ofHom (X := Sec P V.unop) (Y := Sec P V.unop) {
        toFun := fun s ↦ (show Coeff (ring U A) V.unop from
          ρ A (up_le U) a) • s
        map_add' := fun s t ↦ smul_add _ s t
        map_smul' := by
          intro b s
          rw [RingHom.id_apply, ← mul_smul, ← mul_smul]
          exact congrArg (fun r : Coeff (ring U A) V.unop ↦ r • s) (hA (up U V.unop) _ _) }
      naturality := by
        intro V W i
        ext s
        let c (T : Opens U) : Coeff (ring U A) T := ρ A (up_le U) a
        change c W.unop • rst P i.unop.le s = rst P i.unop.le (c V.unop • s)
        rw [rst_smul]
        exact congrArg (fun r : Coeff (ring U A) W.unop ↦ r • rst P i.unop.le s)
          (Oka.Transfer.rr (R := A) (up_mono U i.unop.le) (up_le U) a).symm } }
  naturality := by
    intro P Q k
    ext V s
    exact (map_smul (k.val.app V).hom
      (show Coeff (ring U A) V.unop from ρ A (up_le U) a) s).symm

variable {f : TopCat.of X ⟶ TopCat.of Y}
  (σ : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj A)
  (U : Opens Y)

theorem direct_scalar (a : Coeff R U) (P : SheafOfModules.{0} (ring (pre f U) A)) :
    (direct (partHom σ U)).map ((scalar hA _ (pull σ U a)).app P) =
      (scalar hR U a).app ((direct (partHom σ U)).obj P) := by
  ext V s
  have he : (show Coeff (ring (pre f U) A) (pre (part f U) V.unop) from
      ρ A (up_le (pre f U)) (pull σ U a)) =
      pull (partHom σ U) V.unop
        (show Coeff (ring U R) V.unop from ρ R (up_le U) a) := by
    change _ = ρ A (eq_pre U f V.unop).le (pull σ _ (ρ R (up_le U) a))
    rw [← pull_res, Oka.Transfer.rr]
  exact congrArg (fun r : Coeff (ring (pre f U) A) (pre (part f U) V.unop) ↦
    r • upstairs (partHom σ U) P V.unop s) he

end OpenImage

end ComplexGeometry

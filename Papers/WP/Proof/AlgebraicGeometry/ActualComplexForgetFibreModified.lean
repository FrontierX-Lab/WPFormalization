import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreTraitComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedResolveCollision

/-! The comparison of the tail modification with the contraction chosen on the whole trait. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Trait

variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

open SepTree

variable [Algebra ℂ R] {E : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {t : Fin n} {a : (Spec (CommRingCat.of R)) ⟶ E.prestable.curve}
    (L : Collision E t a)
    (he : a (IsLocalRing.closedPoint R) = E.prestable.marks t (IsLocalRing.closedPoint R))

def modified : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1) :=
  relabelStableFamily (L.family he) (finRotate (n+1)).symm

theorem fresh : (modified L he).prestable.marks 0 = L.w (Fin.last n) := by
  change L.w ((finRotate (n + 1)).symm 0) = _
  rw [(finRotate _).symm_apply_eq.mpr finRotate_last.symm]

theorem old (j : Fin n) : (modified L he).prestable.marks j.succ = L.w j.castSucc := by
  change L.w ((finRotate (n + 1)).symm j.succ) = _
  rw [(finRotate _).symm_apply_eq.mpr (show j.succ = finRotate (n + 1) j.castSucc from
    (finRotate_of_lt j.isLt).symm)]

theorem comparison [IsLocallyNoetherian (Spec (CommRingCat.of R))] (hr : 2 < 2 * g + n)
    (q : (Spec (CommRingCat.of R)) ⟶ k)
    (D : Drop (modified L he)) : ∃ b : D.old ⟶ E, D.c ≫ b.iso.hom = L.D.down := by
  let _ := E.prestable.proper
  let K' := FractionRing R
  let u := Spec.algebraMap R K'
  let G := modified L he
  have hm (j : Fin n) : G.prestable.marks j.succ ≫ L.D.down = E.prestable.marks j := by
    rw [show G.prestable.marks j.succ = _ from old L he j,L.old]
  have hd : algebraMap R K' L.d ≠ 0 :=
    fun h => L.nonzero (IsFractionRing.injective R K' (h.trans (map_zero _).symm))
  have h : L.D.down ≫ E.prestable.projection = G.prestable.projection := rfl
  refine identify (K := K') D (E := E) L.D.down h hm hr q (D.isIsoOn u ?_) ?_
  · intro z T _ _ y hy
    obtain ⟨φ,rfl⟩ := Spec.map_surjective y
    apply retained (A := G) (E := E) L.D.down h hm
    apply L.F.unchanged_fibre L.d φ.hom L.D
    intro hz
    have hd' : L.d ∈ (Spec.map φ (IsLocalRing.closedPoint T)).asIdeal := by
      change φ.hom L.d ∈ IsLocalRing.maximalIdeal T
      rw [hz]
      exact Ideal.zero_mem _
    rw [hy,Subsingleton.elim z (IsLocalRing.closedPoint K')] at hd'
    exact hd ((IsLocalRing.mem_maximalIdeal _).mp hd' |> fun hn => by
      exact not_not.mp (fun hne => hn (isUnit_iff_ne_zero.mpr hne)))
  exact L.F.unchanged_fibre L.d (algebraMap R K') L.D hd


end Trait

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

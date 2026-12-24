import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingExitTypes

/-! Derive the gap-orbit decomposition from actual type classifications and measured placements. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements






open scoped UpperHalfPlane
variable {S : Fixed}




variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ

theorem placed_representatives {L : List ℝ} (B : BoundaryList S i L)
    (E : ExitTypes hS hd i σ B) (T : ReturnTypes hS hd i σ L) :
    Representatives S hS hd i L := by
  choose A a ha ha' ha'' using E.assigned
  choose I b hb hb' hb'' using T.assigned
  let J : Cuts S S.g L := ⟨A,I none,fun k s => I (some (k,s))⟩
  have hd' (j k : Other L) (p : S.Words)
      (h : p ∈ (A j).members (a j)) (h' : p ∈ (A k).members (a k)) : j = k :=
    ExitTypes.codes_disjoint (by rwa [← ha'']) (by rwa [← ha''])
  have hs (k s) : Disjoint ((I none).members (b none))
      ((I (some (k,s))).members (b (some (k,s)))) := by
    rw [hb'',hb'']
    exact Set.disjoint_left.mpr fun _ h h' => by cases T.codes_disjoint h h'
  have hp (k s k' s') (p : S.Words)
      (h : p ∈ (I (some (k,s))).members (b (some (k,s))))
      (h' : p ∈ (I (some (k',s'))).members (b (some (k',s')))) : k = k' ∧ s = s' := by
    rw [hb''] at h h'
    exact Prod.mk.inj (Option.some.inj (T.codes_disjoint h h'))
  let U : J.Seeds := ⟨a,b none,fun k s => b (some (k,s)),ha,hb none,
    fun k s => hb (some (k,s)),hd',hs,hp⟩
  refine ⟨J,U,σ,ha',hb' none,fun k s => hb' (some (k,s)),?_,?_⟩
  · intro e
    obtain ⟨j,hj⟩ := B.get.surjective ⟨(D).destination e,(D).other e⟩
    refine ⟨j,?_⟩
    change (D).edgeCode e ∈ (A j).members (a j)
    rw [ha'']
    exact ⟨e,(congrArg Subtype.val hj).symm,rfl⟩
  intro e
  have he : (D).bendCode e ∈ (I (T.kind e)).members (b (T.kind e)) := by
    rw [hb'']
    exact ⟨e,rfl,rfl⟩
  cases hh : T.kind e with
  | none => exact Or.inl (by rw [hh] at he; exact he)
  | some v =>
    rw [hh] at he
    exact Or.inr ⟨v.1,v.2,he⟩

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

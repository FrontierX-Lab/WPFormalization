import Papers.WP.Proof.Spectral.Supercritical.WeightedStar.SourceRates

/-! A finite selected-edge catalogue, and the genuine mass-preserving
weighted-star construction. Its actual native inputs are supplied below. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NativeRetainedStar
open Finset
open WP.V5.Spectral.SupercriticalStar
open scoped Classical
variable {r:ℕ}

def selectedEdge (E:Finset (Fin r))(j:Fin E.card):Fin r:=(E.equivFin.symm j).val

lemma selectedEdge_mem (E:Finset (Fin r))(j:Fin E.card):selectedEdge E j∈E:=
  (E.equivFin.symm j).property

lemma selectedEdge_injective (E:Finset (Fin r)):Function.Injective (selectedEdge E):=
  Subtype.val_injective.comp E.equivFin.symm.injective

lemma selectedEdge_surjective (E:Finset (Fin r))(e:Fin r)(he:e∈E):
    ∃j,selectedEdge E j=e:=by
  refine ⟨E.equivFin ⟨e,he⟩,?_⟩
  exact congrArg Subtype.val (E.equivFin.symm_apply_apply ⟨e,he⟩)

lemma selectedEdge_sum (E:Finset (Fin r))(W:Fin r→ℝ):
    (∑j:Fin E.card,W (selectedEdge E j))=∑e∈E,W e:=by
  apply Finset.sum_bij (fun j _=>selectedEdge E j)
  · exact fun j _=>selectedEdge_mem E j
  · exact fun i _ j _ hij=>selectedEdge_injective E hij
  · intro e he
    obtain ⟨j,hj⟩:=selectedEdge_surjective E e he
    exact ⟨j,mem_univ _,hj⟩
  · exact fun _ _=>rfl

/-- The actual complement mass is retained, not an arbitrary replacement
root mass. The finite-star constant mode remains genuinely removed. -/
theorem selected_star_mass_and_positive_count (A:ℝ)(E:Finset (Fin r))(W kappa:Fin r→ℝ)
    (hA:0< A)(hW:∀e∈E,0< W e)(hkappa:∀e∈E,0< kappa e)
    (hfrac:(∑e∈E,W e)/A<1):
    let m:Fin E.card→ℝ:=fun j=>W (selectedEdge E j)
    let kappas:Fin E.card→ℝ:=fun j=>kappa (selectedEdge E j)
    let m0:=A-∑e∈E,W e
    0< m0 ∧(∀j,0< m j) ∧(∀j,0< kappas j) ∧
      totalMass m0 m=A ∧leafFraction m0 m=(∑e∈E,W e)/A ∧
      ∀lambda:ℝ,0≤ lambda→
        literalRateCount m kappas ((1-(∑e∈E,W e)/A)*lambda)≤ starPositiveCount m0 m kappas lambda ∧
        starPositiveCount m0 m kappas lambda≤ literalRateCount m kappas lambda:=by
  dsimp only
  have hroot:0< A-∑e∈E,W e:=by
    have hs:∑e∈E,W e< A:=(div_lt_one hA).mp hfrac
    linarith
  have hm:∀j:Fin E.card,0< W (selectedEdge E j):=fun j=>hW _ (selectedEdge_mem E j)
  have hk:∀j:Fin E.card,0< kappa (selectedEdge E j):=fun j=>hkappa _ (selectedEdge_mem E j)
  have htotal:totalMass (A-∑e∈E,W e) (fun j=>W (selectedEdge E j))=A:=by
    unfold totalMass
    rw [selectedEdge_sum]
    ring
  have hrho:leafFraction (A-∑e∈E,W e) (fun j=>W (selectedEdge E j))=(∑e∈E,W e)/A:=by
    unfold leafFraction
    rw [htotal,selectedEdge_sum]
  refine ⟨hroot,hm,hk,htotal,hrho,?_⟩
  intro lambda hlambda
  have hb:=weighted_star_positive_count_bounds (A-∑e∈E,W e)
    (fun j=>W (selectedEdge E j)) (fun j=>kappa (selectedEdge E j)) hroot hm hk lambda hlambda
  simpa only [hrho] using hb

end WP.V5.Stage1.NativeRetainedStar

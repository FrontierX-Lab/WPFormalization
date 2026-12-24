import Papers.WP.Proof.HigherOrder.V5SourceEstimateEnlargement

noncomputable section
namespace WP.HigherOrder.V5

lemma source_common_upper_constant (Cr D Cslt Ctail Cf Coi Co Do Cl Cc : ℝ)
    (hCr : 0 < Cr) (hD : 0 < D) (hCslt : 1 ≤ Cslt) (hCtail : 0 < Ctail)
    (hCf : 0 < Cf) (hCoi : 0 < Coi) (hCo : 0 < Co) (hDo : 0 < Do) (hCl : 0 < Cl) (hCc : 0 < Cc) :
    let C := 1+16+Cr+D+Cslt+Ctail+Cf+Coi+Co+4*Do+Cl+Cc
    1 ≤ C ∧ 16 ≤ C ∧ Cr ≤ C ∧ D ≤ C ∧ Cslt ≤ C ∧ Ctail ≤ C ∧ Coi ≤ C ∧ Co ≤ C ∧
      4*Do ≤ C ∧ Cf+Cl ≤ C ∧ Cl ≤ C ∧ Cc ≤ C := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hCr,hD,hCslt,hCtail,hCf,hCoi,hCo,hDo,hCl,hCc]

end WP.HigherOrder.V5

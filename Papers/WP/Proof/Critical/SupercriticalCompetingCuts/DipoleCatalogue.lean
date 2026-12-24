import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.DipoleReindex
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.CutIntegral
import Papers.WP.Proof.Critical.CutOrbitSummation

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical

/-- The actual two components, named using the sides of one actual edge. -/
def twoSideEndpointEquiv {n r : ℕ} (D : MulticurveCutData n r) (hr : 0 < r)
    (hD : TwoSide D) : Fin 2 ≃ Fin D.components :=
  Equiv.ofBijective (fun b => D.edgeVertex (⟨0,hr⟩,b)) ⟨by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (hD.2 ⟨0,hr⟩ hab)
    · exact False.elim (hD.2 ⟨0,hr⟩ hab.symm)
    · rfl,by
    intro c
    by_cases hc : c=D.edgeVertex (⟨0,hr⟩,0)
    · exact ⟨0,hc.symm⟩
    · exact ⟨1,(other_vertex_unique hD.1 _ _ _ (Ne.symm hc) (hD.2 ⟨0,hr⟩)).symm⟩⟩

def dipoleSkeleton (r : ℕ) : CutSkeleton r 2 := ⟨fun e => e.2⟩

/-- Every actual common two-side boundary is a genuine realization of the
whole dipole graph, retaining each physical edge and its allowed reversal. -/
def twoSideRealization {n r : ℕ} (D : MulticurveCutData n r) (hr : 0 < r)
    (hD : TwoSide D) : (dipoleSkeleton r).Realization D := by
  let V := (twoSideEndpointEquiv D hr hD).symm
  have hf (j : Fin r) : ∃ b : Bool, ∀ s : Fin 2,
      V (D.edgeVertex (j,s))=if b then s.rev else s := by
    have ha : V (D.edgeVertex (j,0))≠V (D.edgeVertex (j,1)) := V.injective.ne (hD.2 j)
    by_cases h : V (D.edgeVertex (j,0))=0
    · refine ⟨false,?_⟩
      intro s
      fin_cases s
      · change V (D.edgeVertex (j,0))=0
        exact h
      · change V (D.edgeVertex (j,1))=1
        exact other_vertex_unique rfl _ _ _ ha (by simpa only [h] using (by decide : (0:Fin 2)≠1))
    · have h0 : V (D.edgeVertex (j,0))=1 :=
        other_vertex_unique rfl _ _ _ (Ne.symm h) (by decide)
      have h1 : V (D.edgeVertex (j,1))=0 := other_vertex_unique rfl _ _ _ ha h
      refine ⟨true,?_⟩
      intro s
      fin_cases s
      · change V (D.edgeVertex (j,0))=1
        exact h0
      · change V (D.edgeVertex (j,1))=0
        exact h1
  exact {vertices:=V
         flip:=fun j => Classical.choose (hf j)
         edge_eq:=fun j => Classical.choose_spec (hf j)}

lemma dipole_degree (r : ℕ) (c : Fin 2) : (dipoleSkeleton r).degree c=r := by
  let E : Fin r ≃ {e : Fin r × Fin 2 // e.2=c} :=
    { toFun:=fun i => ⟨(i,c),rfl⟩
      invFun:=fun e => e.val.1
      left_inv:=fun _ => rfl
      right_inv:=by rintro ⟨⟨i,b⟩,hb⟩;change b=c at hb;subst b;rfl }
  change Fintype.card {e : Fin r × Fin 2 // e.2=c}=r
  simpa only [Fintype.card_fin] using (Fintype.card_congr E).symm

lemma dipole_boundaryCount {n r : ℕ} (gen : Fin 2 → ℕ) (sigma : Fin n → Fin 2) (c : Fin 2) :
    ((dipoleSkeleton r).cutData gen sigma).boundaryCount c=cutCuspHistogram sigma c+r := by
  rw [CutSkeleton.boundaryCount_cuspHistogram,dipole_degree]

/-- The model product of this actual cut is the SAME complete allocation,
not a new numerical object selected to fit a bound. -/
lemma twoSide_zero_volume_product {n r : ℕ} (P : PsiTheory) (D : MulticurveCutData n r)
    (hr : 0 < r) (hD : TwoSide D) :
    cutCuspVolume P D =
      ∏c : Fin 2,volumeModel P ((twoSideRealization D hr hD).genus c)
        (cutCuspHistogram (twoSideRealization D hr hD).cusps c+r) := by
  let R := twoSideRealization D hr hD
  unfold cutCuspVolume
  have he (c : Fin D.components) :
      volumeModel P (D.genus c) (D.boundaryCount c)=
      volumeModel P (R.genus (R.vertices c)) (cutCuspHistogram R.cusps (R.vertices c)+r) := by
    have hg := R.isomorphism.genus_eq c
    have hb := R.isomorphism.boundaryCount_eq c
    change R.genus (R.vertices c)=D.genus c at hg
    change D.boundaryCount c=((dipoleSkeleton r).cutData R.genus R.cusps).boundaryCount (R.vertices c) at hb
    rw [dipole_boundaryCount] at hb
    rw [←hg,hb]
  simp_rw [he]
  exact Equiv.prod_comp R.vertices (fun c => volumeModel P (R.genus c) (cutCuspHistogram R.cusps c+r))

end WP.V5.CompetingCuts

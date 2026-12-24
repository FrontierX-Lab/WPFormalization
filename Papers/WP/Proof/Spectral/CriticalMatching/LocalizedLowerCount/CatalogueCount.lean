import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.EnergyCount

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.LocalizedLowerCount
open Set WP.External
open WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.GoodPantsLowerCount
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  (H:HyperbolicCurveGeometry.{u,v,w} G){g n:ℕ}

lemma no_pants_below_of_zero (X:G.Moduli g n (fun _=>0))(d:ℝ)
    (hd:H.pantsCount X d=0)(γ:H.Primitive g n X)
    (hp:∃U:Finset (Fin n),H.planarSide γ=some U ∧ U.card=2) : d < H.length γ := by
  have hcard:(H.shortPlanar X 2 d).card=0:=by
    change H.planarCount X 2 d=0 at hd
    rwa [H.planarCount_eq_card] at hd
  have hnil:=Finset.card_eq_zero.mp hcard
  by_contra h
  have hmem:γ ∈ H.shortPlanar X 2 d:=(H.mem_shortPlanar X 2 d γ).2 ⟨le_of_not_gt h,hp⟩
  rw [hnil] at hmem
  exact Finset.notMem_empty _ hmem

/-- An exact catalogue of all actual pants in [d,S] has the FULL physical
prefix cardinality when the genuine small-waist count vanishes. -/
lemma catalogue_card_eq_prefix (X:G.Moduli g n (fun _=>0)) (d S:ℝ)(k:ℕ)
    (κ:Fin k→H.Primitive g n X)(hinj:Function.Injective κ)
    (hEnum:∀γ:H.Primitive g n X,
      (H.length γ ∈ Icc d S ∧ ∃U:Finset (Fin n),H.planarSide γ=some U ∧ U.card=2)↔∃i,κ i=γ)
    (hsmall:H.pantsCount X d=0) : k=H.pantsCount X S := by
  classical
  let f:Fin k→{γ:H.Primitive g n X // γ∈H.shortPlanar X 2 S}:=fun i=>
    ⟨κ i,(H.mem_shortPlanar X 2 S _).2
      ⟨((hEnum _).2 ⟨i,rfl⟩).1.2,((hEnum _).2 ⟨i,rfl⟩).2⟩⟩
  have hf:Function.Bijective f:=by
    constructor
    · intro i j h
      apply hinj
      exact congrArg Subtype.val h
    · intro γ
      have hp:=(H.mem_shortPlanar X 2 S γ.val).1 γ.property
      have hd:=no_pants_below_of_zero H X d hsmall γ.val hp.2
      obtain ⟨i,hi⟩:=(hEnum γ.val).1 ⟨⟨hd.le,hp.1⟩,hp.2⟩
      exact ⟨i,Subtype.ext hi⟩
  have hcard:=Fintype.card_congr (Equiv.ofBijective f hf)
  simp only [Fintype.card_fin,Fintype.card_coe] at hcard
  change k=H.planarCount X 2 S
  rw [H.planarCount_eq_card]
  exact hcard

end WP.V5.Stage1.LocalizedLowerCount

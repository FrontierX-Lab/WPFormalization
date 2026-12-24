import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedValuativeCriterion

/-! A generic comparison reconstructed from matrices still preserves
the ordered markings on the whole reduced base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

open MarkedParameter

variable {g n : ℕ} {S T : Scheme.{0}} (F G : StableMarkedCurveFamily S g n)
    (i : T ⟶ S)

local notation "p" => F.prestable.projection
local notation "q" => G.prestable.projection

/-- The mark conditions over a reduced base follow from the dense generic test. -/
theorem markedIsoRestriction_of_unmarked [IsReduced S] [IsDominant i]
    (a : cartesianStableFamily F i ⟶ cartesianStableFamily G i)
    (c : S ⟶ S) (hc : c = 𝟙 S)
    (u : T ⟶ S) (hu : u = i) (hw : u ≫ c = i)
    (z : pullback p c ≅ pullback q c) (hz : z.hom ≫ pullback.snd q c = pullback.snd p c)
    (he : a.iso.hom ≫ pullback.fst q i =
      markedCartesianRestriction p c u i hw ≫ z.hom ≫ pullback.fst q c) :
    ∃ b, markedIsoRestriction F G i b = a := by
  subst c
  subst u
  let P : Over S := Over.mk (𝟙 S)
  let W : Over S := Over.mk i
  let l : W ⟶ P := Over.homMk i hw
  let _ : IsProper q := G.prestable.proper
  let _ : IsReduced P.left := ‹IsReduced S›
  have hm := (marks_iff F G (P := P) z hz l a.iso.hom a.hom_over he).mpr a.marks
  have hd (j : Fin n) : image F G (P := P) z hz j = target G P j := by
    let f := image F G (P := P) z hz j
    let k := target G P j
    have hs : f.left ≫ q = k.left ≫ q := (Over.w f).trans (Over.w k).symm
    apply Over.OverMorphism.ext
    exact ext_of_isDominant_of_isSeparated q hs i
      (congrArg (fun t : W ⟶ Over.mk q => t.left) (hm j))
  have hr : a.iso.hom ≫ pullback.fst q i =
      restriction p l ≫ z.hom ≫ pullback.fst q P.hom := he
  have hm' (j : Fin n) := hd j
  have hb := (marks_iff F G (P := P) z hz (𝟙 P) z.hom hz (by
    have r : restriction p (𝟙 P) = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [restriction_fst, Category.id_comp]
      · rw [restriction_snd, Category.id_comp]
        exact Category.comp_id _
    rw [r, Category.id_comp])).mp (fun j => congrArg (𝟙 P ≫ ·) (hm' j))
  let b : cartesianStableFamily F (𝟙 S) ⟶ cartesianStableFamily G (𝟙 S) := ⟨z, hz, hb⟩
  refine ⟨b, ?_⟩
  apply MarkedParameter.ext F G (T := W)
  exact (stableMarkedPullHomRestriction_fst F G (𝟙 S) (𝟙 S) b i i i hw hw).trans hr.symm

theorem dominant_fractionSpec (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] : IsDominant (Spec.algebraMap R K) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (algebraMap R K))
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  intro x hx
  have h : x = 0 := IsFractionRing.injective R K ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
  rw [h]
  exact (nilradical R).zero_mem

end WP.AlgebraicGeometry.MarkedCurves

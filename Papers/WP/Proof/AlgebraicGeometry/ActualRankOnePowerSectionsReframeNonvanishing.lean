import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingIsomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage

/-! The actual nonvanishing open of a powered section is unchanged by
an isomorphism of lines and the original independently chosen frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {M N : X.Modules} {ι κ : Type}
  (O : ι → X.Opens) (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (P : κ → X.Opens) (G : ∀ j, N.over (P j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (P j)))
  (e : M ≅ N) (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev v (i j : κ) : Γ(X, P i ⊓ P j) := actualOpenFrameTransition P G i j
private abbrev E (d : ℕ) := actualRankOnePowerSections_isoOfSheafIso O F P G e hO hP d

private abbrev A := Sum.elim O P
private def B : ∀ k, M.over (A O P k) ≅ SheafOfModules.unit (X.ringCatSheaf.over (A O P k)) :=
  fun k => match k with
    | Sum.inl i => F i
    | Sum.inr j => (SheafOfModules.overFunctor X.ringCatSheaf (P j)).mapIso e ≪≫ G j

private abbrev res {U V : X.Opens} (h : V ≤ U) := (X.presheaf.map (homOfLE h).op).hom

set_option maxHeartbeats 850000 in
-- The mixed transition is the unit of the common actual frame overlap.
private theorem mixedChartOpen {d : ℕ} (s : actualZariskiLinePowerSections O (u O F) d)
    (i : ι) (j : κ) :
    (O i ⊓ P j) ⊓ actualZariskiLinePowerSections_chartOpen O (u O F) s i =
      (O i ⊓ P j) ⊓
        actualZariskiLinePowerSections_chartOpen P (v P G) (E O F P G e hO hP d s) j := by
  let W := O i ⊓ P j
  let a : W ≤ (⊤ : X.Opens) ⊓ O i := le_inf le_top inf_le_left
  let b : W ≤ (⊤ : X.Opens) ⊓ P j := le_inf le_top inf_le_right
  let k : W ≤ O i ⊓ P j := le_inf inf_le_left inf_le_right
  let t := E O F P G e hO hP d s
  let a₀ : Γ(X, O i ⊓ P j)ˣ :=
    actualOpenFrameTransition (A O P) (B O F P G e) (.inl i) (.inr j)
  let μ : Γ(X, W)ˣ := a₀.map (res k).toMonoidHom
  have h : res a (s.val i) = (μ : Γ(X, W)) ^ d * res b (t.val j) :=
    actualRankOnePowerSections_isoOfSheafIso_overlap O F P G e hO hP s i j
      (W := W) inf_le_left inf_le_right
  change W ⊓ X.basicOpen (s.val i) = W ⊓ X.basicOpen (t.val j)
  rw [← X.basicOpen_res (f := s.val i) (homOfLE a).op,
    ← X.basicOpen_res (f := t.val j) (homOfLE b).op]
  change X.basicOpen (res a (s.val i)) = X.basicOpen (res b (t.val j))
  rw [h, X.basicOpen_mul, X.basicOpen_of_isUnit (μ.isUnit.pow d),
    inf_eq_right.mpr (X.basicOpen_le (f := res b (t.val j)))]

/-- The genuine global nonvanishing open is the same after changing
the original line and all its affine frames by an exact isomorphism. -/
theorem actualRankOnePowerSections_isoOfSheafIso_nonvanishing
    {d : ℕ} (s : actualZariskiLinePowerSections O (u O F) d) :
    actualZariskiLinePowerSections_nonvanishing P (v P G) (E O F P G e hO hP d s) =
      actualZariskiLinePowerSections_nonvanishing O (u O F) s := by
  ext x
  have hxO : x ∈ iSup O := hO.symm ▸ Opens.mem_top x
  have hxP : x ∈ iSup P := hP.symm ▸ Opens.mem_top x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxO
    have hPj : x ∈ P j := (X.basicOpen_le _ hj).2
    have hW : x ∈ (O i ⊓ P j) ⊓
        actualZariskiLinePowerSections_chartOpen P (v P G) (E O F P G e hO hP d s) j :=
      ⟨⟨hi, hPj⟩, hj⟩
    rw [← mixedChartOpen O F P G e hO hP s i j] at hW
    exact Opens.mem_iSup.mpr ⟨i, hW.2⟩
  · intro hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxP
    have hOi : x ∈ O i := (X.basicOpen_le _ hi).2
    have hW : x ∈ (O i ⊓ P j) ⊓ actualZariskiLinePowerSections_chartOpen O (u O F) s i :=
      ⟨⟨hOi, hj⟩, hi⟩
    rw [mixedChartOpen O F P G e hO hP s i j] at hW
    exact Opens.mem_iSup.mpr ⟨j, hW.2⟩

end WP.AlgebraicGeometry

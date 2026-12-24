import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerSectionsReframeNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso

/-! An exact section lift over an intermediate scheme determines the
nonvanishing open of a section in the original direct pulled frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

/-- Changing only the presentation of equal transition coefficients leaves
the nonvanishing open of a powered section unchanged. -/
theorem actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq
    {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
    {u v : ∀ i j, Γ(X, O i ⊓ O j)} (h : u = v) {d : ℕ}
    (s : actualZariskiLinePowerSections O u d) :
    ∃ t : actualZariskiLinePowerSections O v d,
      actualZariskiLinePowerSections_nonvanishing O v t =
        actualZariskiLinePowerSections_nonvanishing O u s := by
  subst v
  exact ⟨s, rfl⟩

variable {X Y Z : Scheme.{0}} {M : X.Modules} {N : Y.Modules} {ι κ : Type}
  (O : ι → X.Opens) (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (P : κ → Y.Opens) (G : ∀ j, N.over (P j) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P j)))
  {f : Y ⟶ X} {k : Z ⟶ Y} {j : Z ⟶ X}
  (b : (Scheme.Modules.pullback f).obj M ≅ N) (h : k ≫ f = j)
  (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private abbrev coeff {W : Scheme.{0}} {L : W.Modules} {I : Type} (U : I → W.Opens)
    (E : ∀ i, L.over (U i) ≅ SheafOfModules.unit (W.ringCatSheaf.over (U i)))
    (i j : I) : Γ(W, U i ⊓ U j) := actualOpenFrameTransition U E i j

private abbrev U (i : ι) := j ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O (coeff O F) j

include b h hO hP

set_option maxHeartbeats 650000 in
-- Compare two genuinely different atlases on the same actual pullback line.
/-- Lift the nonvanishing of an original directly pulled rank-one section
using any intermediate atlas and an exact lift in the inherited frames. -/
theorem actualRankOnePowerSections_nonvanishing_of_intermediateLift
    {d : ℕ} (hLift : Function.Surjective
      (actualZariskiLinePowerSections_pullback P (coeff P G) k d))
    (s : actualZariskiLinePowerSections (U (j := j) O) (u (j := j) O F) d) :
    ∃ t : actualZariskiLinePowerSections P (coeff P G) d,
      k ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing P (coeff P G) t =
        actualZariskiLinePowerSections_nonvanishing (U (j := j) O) (u (j := j) O F) s := by
  let L := (Scheme.Modules.pullback j).obj M
  let V := fun i => k ⁻¹ᵁ P i
  let D := actualRankOneFrame_pullback O F j (Iso.refl L) hO
  let e : (Scheme.Modules.pullback k).obj N ≅ L :=
    (Scheme.Modules.pullback k).mapIso b.symm ≪≫
      ((Scheme.Modules.pullbackComp k f).app M) ≪≫ (Scheme.Modules.pullbackCongr h).app M
  let W := actualRankOneFrame_pullback P G k e hP
  have hU : iSup (U (j := j) O) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hO, Scheme.Hom.preimage_top]
  have hV : iSup V = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hP, Scheme.Hom.preimage_top]
  have hD : coeff (U (j := j) O) D = u (j := j) O F :=
    actualRankOneFrame_pullback_transition O F j (Iso.refl L) hO
  obtain ⟨s₀, hs₀⟩ :=
    actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq (U (j := j) O) hD.symm s
  let a := actualRankOnePowerSections_isoOfSheafIso (U (j := j) O) D V W
    (Iso.refl L) hU hV d s₀
  have ha : actualZariskiLinePowerSections_nonvanishing V (coeff V W) a =
      actualZariskiLinePowerSections_nonvanishing (U (j := j) O) (coeff (U (j := j) O) D) s₀ :=
    actualRankOnePowerSections_isoOfSheafIso_nonvanishing (U (j := j) O) D V W
      (Iso.refl L) hU hV s₀
  have hW : coeff V W = actualZariskiGluedLine_restrictTransition P (coeff P G) k :=
    actualRankOneFrame_pullback_transition P G k e hP
  obtain ⟨a₀, ha₀⟩ := actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq V hW a
  obtain ⟨t, ht⟩ := hLift a₀
  refine ⟨t, ?_⟩
  rw [← actualZariskiLinePowerSections_nonvanishing_pullback P (coeff P G) k t, ht]
  exact ha₀.trans (ha.trans hs₀)

end WP.AlgebraicGeometry

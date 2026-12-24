import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualCoreChamber
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPLeafFrame
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.PositiveBMZChartGeometry

/-! The common inner tiles and their genuine side identifications on the
same original old and positive BMZ samples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
universe u v w

namespace WP.V5.CuspOpening

open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.CoreMarking WP.V5.DenseGeometry
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry OpeningHead SideDevelopment

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ}
  {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource B 0 (N+2) hs}
  {S : ClassicalBorderedTypeSource W} {L : ℝ} {hL : 0 < L}

/-- Opening the target leaf preserves the original inner developed charts
and every inner and non-target side identification. The old portion of the
same positive convex core is exactly the retained part of the old chamber. -/
theorem actual_bmz_chart_original_inner_tiles_ae (F : ClassicalFiniteGeometrySource)
    (D : ClassicalFiniteWPDictionary B N hs W F) (BMZ : ClassicalPositiveBMZChart S hL) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      ∃ (t : StrictFiniteTree 0), t.val = (D.encode X).1 ∧
        let R := F.realize t
        let atlas := R.geometry.atlas
        let d := openingStrength L
        let Γ := openingFoldSurfaceGroup atlas d (openingStrength_pos hL).le
        ∃ (q : PSL2) (Apos : Vertex (.inl t.val) → PSL2)
          (η : MarkedRepresentation W.referencePeripheral (oneBoundaryLengths (N+2) L)),
          (Deck (B.group 0 (N+2) hs X)).map (MulAut.conj q).toMonoidHom = holonomyGroup atlas ∧
          q * ((W.sourceCusps X).peripheral.generator 0 : PSL2) * q⁻¹ =
            (QuotientGroup.mk (openingMatrix 0) : PSL2) ∧
          S.toOriginal (oneBoundaryLengths (N+2) L) (oneBoundaryLengths_nonneg _ _ hL.le)
            (toModuli η) = openActualWPCusp D BMZ.decode X ∧
          (markedImage η).val.group = Γ.val.group.map (MulAut.conj (Apos (rootVertex _))).toMonoidHom ∧
          (∀ v, Apos v = Apos (rootVertex _) * atlas.chart v) ∧
          (∀ (v w : Vertex (.inl t.val)) (i j : Fin 3) (r : ℝ), AdjacentSides (.inl t.val) v i w j →
            Apos v • sidePoint i r =
              Apos w • sidePoint j (vertexCentre (.inl t.val) v i+vertexCentre (.inl t.val) w j-r)) ∧
          (∀ i : OpeningFoldIndex t.val, i.val ≠ rootVertex _ →
            bmzDegreeOneDevelopedLeafPairing Apos hL i =
              Apos (rootVertex _) * openingFoldGenerator atlas 0 i * (Apos (rootVertex _))⁻¹) ∧
          openingPhysicalChamber atlas 0 = openingPhysicalChamber atlas d ∩ {z | 0 ≤ z.re} ∧
          (openingPhysicalChamber atlas d ∩ CoreCover.coreDomain (Deck Γ)) ∩ {z | 0 ≤ z.re} =
            openingPhysicalChamber atlas 0 ∩ openingTargetHalfDisk d := by
  have hMap := Measure.ae_smul_measure BMZ.degree_one_development (labelledChartConstant N)
  rw [←D.labelled_pushforward] at hMap
  have hCovered := Measure.ae_smul_measure (ae_of_ae_map D.measurable_encode.aemeasurable hMap)
    ((G.wpMeasure 0 (N+2) (fun _ => 0) univ)⁻¹)
  filter_upwards [old_wp_opening_leaf_period_one_ae D,hCovered] with X hOld hNew
  obtain ⟨ht,q,hOld,hRoot⟩ := hOld
  obtain ⟨t,ht',Apos,hA,η,hη,hGroup⟩ := hNew
  have hEq : t = (⟨(D.encode X).1,ht⟩ : StrictFiniteTree 0) := Subtype.ext ht'
  subst t
  let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
  let R := F.realize t
  have hAtlas := match_original_inner_development_of_bmz_steps t R Apos hA
  have hPositive := bmz_degree_one_glued_holonomy_eq_actual_opening t R Apos hA hL
  refine ⟨t,rfl,q,Apos,η,hOld,hRoot,hη,hGroup.trans hPositive,hAtlas,?_,?_,
    original_chamber_eq_nonnegative_part_of_opening R.geometry.atlas (openingStrength_pos hL).le,
    actual_positive_core_unchanged_side_eq_retained_old_chamber t R (openingStrength_pos hL)⟩
  · intro v w i j r hvw
    rw [hAtlas v,hAtlas w,mul_smul,mul_smul,R.geometry.atlas.edge_match v w i j r hvw]
  · intro i hi
    rw [bmz_degree_one_leaf_pairing_eq_actual_opening t R Apos hA hL i]
    simp only [openingFoldGenerator,ite_eq_right hi]
    rfl

end WP.V5.CuspOpening

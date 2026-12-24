import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarRecognition.Realization
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeBudget

/-! Genuine recognition of every ordered two-edge cut with properly nested
actual planar cusp sides. The complete path marking is proved from the old
connected cut/Euler/side definitions, rather than assumed from numeric type. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanarRecognition
open WP.External WP.RandomGeometry WP.Critical Finset
open WP.V5.Stage1.NestedPlanarOrbits
open scoped Classical
variable {n g:ℕ}(D:MulticurveCutData n 2)

theorem nested_planar_cut_realization (hg:1≤g)(hc:D.ConnectedWithin univ)
    (heuler:(∑c,D.genus c)+2+1=g+D.components)
    (S0 S1:Finset (Fin n))(hp0:D.PlanarSide 0 S0)(hp1:D.PlanarSide 1 S1)
    (hproper:S1⊂S0)(hne:S1.Nonempty):
    ∃F:pathSkeleton.Realization D,(∀i∈planarVertices,F.genus i=0) ∧
      cutCuspHistogram F.cusps 2=S1.card ∧
      cutCuspHistogram F.cusps 1+cutCuspHistogram F.cusps 2=S0.card:=by
  obtain ⟨U0,hside0,hgen0,hcusp0⟩:=hp0
  obtain ⟨U1,hside1,hgen1,hcusp1⟩:=hp1
  have hcuts:∀e:Fin 2,∃U,D.IsSide e U:=by
    intro e
    fin_cases e
    · exact ⟨U0,hside0⟩
    · exact ⟨U1,hside1⟩
  have hplanar:∀e:Fin 2,∃U,D.IsSide e U∧D.SideGenus U 0:=by
    intro e
    fin_cases e
    · exact ⟨U0,hside0,hgen0⟩
    · exact ⟨U1,hside1,hgen1⟩
  obtain ⟨root,hroot,hzero⟩:=PlanarCut.exists_unique_genus_root D hg hc heuler hplanar
  let v:Fin 3≃Fin D.components:=PlanarCut.vertexEquivRoot D hc hcuts root
  have hv0:v 0=root:=PlanarCut.vertexEquivRoot_zero D hc hcuts root
  have hpos:0<D.genus root:=by omega
  have hr0:v 0∉U0:=by
    rw [hv0]
    exact PlanarCut.root_not_mem_planar_side D hc hcuts root hpos 0 U0 hside0 hgen0
  have hr1:v 0∉U1:=by
    rw [hv0]
    exact PlanarCut.root_not_mem_planar_side D hc hcuts root hpos 1 U1 hside1 hgen1
  obtain ⟨hU0,hU1⟩:=strict_nested_sides_forms D v U0 U1 hside0.1 hside1.1 hr0 hr1
    (by simpa only [hcusp0,hcusp1] using hproper) (by simpa only [hcusp1] using hne)
  have finish (w:Fin 3≃Fin D.components)(hw0:w 0=root)
      (hwU0:U0={w 1,w 2})(hwU1:U1={w 2}):
      ∃F:pathSkeleton.Realization D,(∀i∈planarVertices,F.genus i=0) ∧
        cutCuspHistogram F.cusps 2=S1.card ∧
        cutCuspHistogram F.cusps 1+cutCuspHistogram F.cusps 2=S0.card:=by
    obtain ⟨F,hF,hgF⟩:=exists_realization_of_nested_vertex_sides D w
      (by simpa only [hwU0] using hside0) (by simpa only [hwU1] using hside1)
      (fun c hc=>hzero c (by simpa only [hw0] using hc))
    refine ⟨F,hgF,?_,?_⟩
    · rw [cusp_count_at_vertex D w F hF 2,←hwU1,hcusp1]
    · rw [←outer_cusp_count D w F hF,←hwU0,hcusp0]
  rcases hU1 with hi|hi
  · let w:Fin 3≃Fin D.components:=(Equiv.swap (1:Fin 3) 2).trans v
    apply finish w
    · have he:Equiv.swap (1:Fin 3) 2 0=0:=by decide
      simpa only [w,Equiv.trans_apply,he] using hv0
    · simpa [w,Finset.pair_comm] using hU0
    · simpa [w] using hi
  · exact finish v hv0 hU0 hi

end WP.V5.Stage1.NestedPlanarRecognition

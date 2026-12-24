import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Atlas

/-! The literal finite side-product already determines a normalized atlas
for every original Code. This constructs NO metric or quotient realization. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.CanonicalGraftAtlas
open WP.V5.Local WP.V5.Brownian.BC.Geometry Common VertexRoot SideDevelopment CodeCoordinates

theorem developingStep_smul (j k : Fin 3) (c t : ℝ) :
    developingStep j k c • sidePoint k (c-t) = sidePoint j t := by
  rw [developingStep,←seamMap_smul j k c t,inv_smul_smul]

theorem canonical_chart_step (c : Code) (v w : Vertex c) (j k : Fin 3)
    (h : AdjacentSides c v j w k) :
    CodeCoordinates.chartAt c w.val=CodeCoordinates.chartAt c v.val*developingStep j k
      (vertexCentre c v j+vertexCentre c w k) := by
  obtain ⟨rfl,p,hw,hp⟩ := h
  have hpv : ValidAddress c p := by simpa only [hw] using w.property
  have hew : w=addressVertex c p hpv := Subtype.ext hw
  rcases hp with ⟨rfl,hv,rfl⟩ | ⟨q,b,rfl,hv,rfl⟩
  · have hev : v=rootVertex c := Subtype.ext hv
    rw [hev,hew]
    simp only [CodeCoordinates.chartAt,addressVertex,rootVertex,addressDevelopment,List.reverseRecOn_nil,
      one_mul,addressCentre_eq c [] hpv]
  · have hqv : ValidAddress c q := by simpa only [hv] using v.property
    have hev : v=addressVertex c q hqv := Subtype.ext hv
    rw [hev,hew]
    simp only [CodeCoordinates.chartAt,addressVertex,addressDevelopment,List.reverseRecOn_concat,
      addressCentre_eq c q hqv,addressCentre_eq c (q++[b]) hpv,childSide]

def canonicalCodeAtlas (c : Code) : DevelopingAtlas c where
  chart v := CodeCoordinates.chartAt c v.val
  root_chart := rfl
  edge_match v w j k t h := by
    rw [canonical_chart_step c v w j k h,mul_smul,developingStep_smul]

theorem codeAtlas_paired_match {c : Code} (D : DevelopingAtlas c)
    (v w : Vertex c) (j k : Fin 3) (t : ℝ) (h : Paired c v j w k) :
    D.chart v • sidePoint j t =
      D.chart w • sidePoint k (vertexCentre c v j+vertexCentre c w k-t) := by
  rcases h with h | h
  · exact D.edge_match v w j k t h
  · have he := D.edge_match w v k j (vertexCentre c v j+vertexCentre c w k-t) h
    have ht : vertexCentre c w k+vertexCentre c v j-
        (vertexCentre c v j+vertexCentre c w k-t)=t := by ring
    rw [ht] at he
    exact he.symm

theorem zeroStep_smul (t : ℝ) : developingStep 0 0 0 • sidePoint 0 t=sidePoint 0 (-t) := by
  simpa only [neg_neg,zero_sub] using developingStep_smul 0 0 0 (-t)

end WP.V5.Brownian.BC.CanonicalGraftAtlas

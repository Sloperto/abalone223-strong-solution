import Abalone.Rules

/-! Kernel-checked local geometry for the unchanged move generator: ten cells
times six unit directions. These facts contain no occupancy or game values. -/

namespace Abalone.Rules.RawGeometry
@[simp] theorem neighbor_a_0 : neighbor .a (1,0) = some .b := by decide
@[simp] theorem neighbor_a_1 : neighbor .a (0,1) = some .e := by decide
@[simp] theorem neighbor_a_2 : neighbor .a (-1,1) = some .d := by decide
@[simp] theorem neighbor_a_3 : neighbor .a (-1,0) = none := by decide
@[simp] theorem neighbor_a_4 : neighbor .a (0,-1) = none := by decide
@[simp] theorem neighbor_a_5 : neighbor .a (1,-1) = none := by decide
@[simp] theorem neighbor_b_0 : neighbor .b (1,0) = some .c := by decide
@[simp] theorem neighbor_b_1 : neighbor .b (0,1) = some .f := by decide
@[simp] theorem neighbor_b_2 : neighbor .b (-1,1) = some .e := by decide
@[simp] theorem neighbor_b_3 : neighbor .b (-1,0) = some .a := by decide
@[simp] theorem neighbor_b_4 : neighbor .b (0,-1) = none := by decide
@[simp] theorem neighbor_b_5 : neighbor .b (1,-1) = none := by decide
@[simp] theorem neighbor_c_0 : neighbor .c (1,0) = none := by decide
@[simp] theorem neighbor_c_1 : neighbor .c (0,1) = some .g := by decide
@[simp] theorem neighbor_c_2 : neighbor .c (-1,1) = some .f := by decide
@[simp] theorem neighbor_c_3 : neighbor .c (-1,0) = some .b := by decide
@[simp] theorem neighbor_c_4 : neighbor .c (0,-1) = none := by decide
@[simp] theorem neighbor_c_5 : neighbor .c (1,-1) = none := by decide
@[simp] theorem neighbor_d_0 : neighbor .d (1,0) = some .e := by decide
@[simp] theorem neighbor_d_1 : neighbor .d (0,1) = some .h := by decide
@[simp] theorem neighbor_d_2 : neighbor .d (-1,1) = none := by decide
@[simp] theorem neighbor_d_3 : neighbor .d (-1,0) = none := by decide
@[simp] theorem neighbor_d_4 : neighbor .d (0,-1) = none := by decide
@[simp] theorem neighbor_d_5 : neighbor .d (1,-1) = some .a := by decide
@[simp] theorem neighbor_e_0 : neighbor .e (1,0) = some .f := by decide
@[simp] theorem neighbor_e_1 : neighbor .e (0,1) = some .i := by decide
@[simp] theorem neighbor_e_2 : neighbor .e (-1,1) = some .h := by decide
@[simp] theorem neighbor_e_3 : neighbor .e (-1,0) = some .d := by decide
@[simp] theorem neighbor_e_4 : neighbor .e (0,-1) = some .a := by decide
@[simp] theorem neighbor_e_5 : neighbor .e (1,-1) = some .b := by decide
@[simp] theorem neighbor_f_0 : neighbor .f (1,0) = some .g := by decide
@[simp] theorem neighbor_f_1 : neighbor .f (0,1) = some .j := by decide
@[simp] theorem neighbor_f_2 : neighbor .f (-1,1) = some .i := by decide
@[simp] theorem neighbor_f_3 : neighbor .f (-1,0) = some .e := by decide
@[simp] theorem neighbor_f_4 : neighbor .f (0,-1) = some .b := by decide
@[simp] theorem neighbor_f_5 : neighbor .f (1,-1) = some .c := by decide
@[simp] theorem neighbor_g_0 : neighbor .g (1,0) = none := by decide
@[simp] theorem neighbor_g_1 : neighbor .g (0,1) = none := by decide
@[simp] theorem neighbor_g_2 : neighbor .g (-1,1) = some .j := by decide
@[simp] theorem neighbor_g_3 : neighbor .g (-1,0) = some .f := by decide
@[simp] theorem neighbor_g_4 : neighbor .g (0,-1) = some .c := by decide
@[simp] theorem neighbor_g_5 : neighbor .g (1,-1) = none := by decide
@[simp] theorem neighbor_h_0 : neighbor .h (1,0) = some .i := by decide
@[simp] theorem neighbor_h_1 : neighbor .h (0,1) = none := by decide
@[simp] theorem neighbor_h_2 : neighbor .h (-1,1) = none := by decide
@[simp] theorem neighbor_h_3 : neighbor .h (-1,0) = none := by decide
@[simp] theorem neighbor_h_4 : neighbor .h (0,-1) = some .d := by decide
@[simp] theorem neighbor_h_5 : neighbor .h (1,-1) = some .e := by decide
@[simp] theorem neighbor_i_0 : neighbor .i (1,0) = some .j := by decide
@[simp] theorem neighbor_i_1 : neighbor .i (0,1) = none := by decide
@[simp] theorem neighbor_i_2 : neighbor .i (-1,1) = none := by decide
@[simp] theorem neighbor_i_3 : neighbor .i (-1,0) = some .h := by decide
@[simp] theorem neighbor_i_4 : neighbor .i (0,-1) = some .e := by decide
@[simp] theorem neighbor_i_5 : neighbor .i (1,-1) = some .f := by decide
@[simp] theorem neighbor_j_0 : neighbor .j (1,0) = none := by decide
@[simp] theorem neighbor_j_1 : neighbor .j (0,1) = none := by decide
@[simp] theorem neighbor_j_2 : neighbor .j (-1,1) = none := by decide
@[simp] theorem neighbor_j_3 : neighbor .j (-1,0) = some .i := by decide
@[simp] theorem neighbor_j_4 : neighbor .j (0,-1) = some .f := by decide
@[simp] theorem neighbor_j_5 : neighbor .j (1,-1) = some .g := by decide
end Abalone.Rules.RawGeometry

import Abalone.StructuralDNB

/-!
# E-DIRECT: an E win of `W` leaves E or ejects

`proofs/EMPTY_CENTER_DIRECT_GEOMETRY.md` closes the E start in two steps. Theorem E-DIRECT: an E
position is an immediate exit, a copy of the six K_E losses (`kE`), or has a move after which the
opponent has no C0 and every reply leaves the side that moved a guard: C0, a safe entry or a source
of R (`entryCheck`). Lemma EF: from an E position without an immediate exit no move stays in E and
reaches a copy of K_E (`efCheck`). Both are computed on every E board, one theorem for each of the
56 black triples of section 1 (`row_abc` ... `row_bgi`). With R's non-loss the third case of
E-DIRECT is not in `L` (`e_not_L`), so an E position of `L` is a copy of K_E (`e_L_in_K`), and an
E position of `W` ejects or has a move out of E into `L` (`e_exit`).

The prose chooses the entry by eight occupancy rules (ED1-ED8) and names the prior defence gates.
The computation instead finds some move with the guard property on every board, and reads the
gates through R's source region `RSource.admitted`. Section 1 groups the 56 triples into 17 rows
by board symmetry; here the rows are only a listing (`outerTriples`, `outer_cover`), and no
symmetry is used. Neither the chapter table nor the level table enters; R's own certificates do.
-/

namespace Abalone.StructuralEDirect
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralWin
open Abalone.StructuralClasses (wle_up c0_level owns_turn owns_other)
open Abalone.StructuralArgument (onLive onLive_at own_none_of_kindE)
open Abalone.StructuralDNB (guards not_W wle_live lle_live wle_cases lle_cases)

/-- EL1-EL6 of E-DIRECT section 1, black to move and losing. -/
def kE : List Board :=
  [board [a,b,h] [g,i,j] .first, board [a,b,j] [d,h,i] .first, board [a,c,h] [g,i,j] .first,
   board [a,d,j] [b,h,i] .first, board [a,d,j] [c,h,i] .first, board [a,d,j] [g,h,i] .first]

/-- After the move `u` the side to move has no C0, and every reply leaves a guard. -/
def blocks (u : Rules.Position) : Bool := !c0 u.val && (Rules.successors u).all guards

/-- Some move blocks. -/
def held (t : Rules.Position) : Bool := (Rules.successors t).any blocks

/-- Theorem E-DIRECT at one board. -/
def entryCheck (x : Board) : Bool :=
  !(kindE x && Rules.liveBoard x) || RMemory.immediate x || (orbits kE).contains x || onLive held x

/-- Lemma EF at one board. -/
def efCheck (x : Board) : Bool :=
  !(kindE x && Rules.liveBoard x) || RMemory.immediate x ||
    onLive (fun s => (Rules.successors s).all fun t => !(kindE t.val && (orbits kE).contains t.val)) x

/-- Both, on every board with the given black triple. -/
def eRow (bl : CellSet) : Bool :=
  XFoundation.triples.all fun gr => [Player.first, Player.second].all fun tn =>
    entryCheck ⟨bl, gr, tn⟩ && efCheck ⟨bl, gr, tn⟩

/-- The 56 black triples on the outer ring, in the 17 rows of E-DIRECT section 1. -/
def outerTriples : List CellSet :=
  [CellSet.ofList [a,b,c], CellSet.ofList [h,i,j],
   CellSet.ofList [a,b,d], CellSet.ofList [b,c,g], CellSet.ofList [d,h,i], CellSet.ofList [g,i,j],
   CellSet.ofList [a,b,g], CellSet.ofList [b,c,d], CellSet.ofList [d,i,j], CellSet.ofList [g,h,i],
   CellSet.ofList [a,b,h], CellSet.ofList [a,h,i], CellSet.ofList [b,c,j], CellSet.ofList [c,i,j],
   CellSet.ofList [a,b,i], CellSet.ofList [b,c,i], CellSet.ofList [b,h,i], CellSet.ofList [b,i,j],
   CellSet.ofList [a,b,j], CellSet.ofList [a,i,j], CellSet.ofList [b,c,h], CellSet.ofList [c,h,i],
   CellSet.ofList [a,c,d], CellSet.ofList [a,c,g], CellSet.ofList [d,h,j], CellSet.ofList [g,h,j],
   CellSet.ofList [a,c,h], CellSet.ofList [a,c,j], CellSet.ofList [a,h,j], CellSet.ofList [c,h,j],
   CellSet.ofList [a,c,i], CellSet.ofList [b,h,j],
   CellSet.ofList [a,d,g], CellSet.ofList [c,d,g], CellSet.ofList [d,g,h], CellSet.ofList [d,g,j],
   CellSet.ofList [a,d,h], CellSet.ofList [c,g,j],
   CellSet.ofList [a,d,i], CellSet.ofList [b,d,h], CellSet.ofList [b,g,j], CellSet.ofList [c,g,i],
   CellSet.ofList [a,d,j], CellSet.ofList [a,g,j], CellSet.ofList [c,d,h], CellSet.ofList [c,g,h],
   CellSet.ofList [a,g,h], CellSet.ofList [c,d,j],
   CellSet.ofList [a,g,i], CellSet.ofList [b,d,j], CellSet.ofList [b,g,h], CellSet.ofList [c,d,i],
   CellSet.ofList [b,d,g], CellSet.ofList [d,g,i],
   CellSet.ofList [b,d,i], CellSet.ofList [b,g,i]]

/-! ## Fast 10-bit stratified bitmask engine (shared with `StructuralDNS`, `StructuralSCurrent`, `StructuralProse`) -/

def fastIdx10 (own opp : Nat) : Nat :=
  120 * XFoundation.Fast10.colexRank10 own + XFoundation.Fast10.colexRank10 opp

def c1Mask10 : Nat := 0x3f0000f00000000000000000001f80000000f00000000000000003c01f803f0000f00000000000000003c01f803f0000f00000000000000001c00380070000100000000000000002c00c001800000000000000000000034015002a00004000000000000000038018003000000000000000000000000000000000000000000000007803f00000003f0000f000000000007803f00000003f0000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff000ff80000007f0000000001e0003f0001f80000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e6803f3c01f803f0000f00000000000380071c003800700001000000000000000000000000000000000000000006802a34015002a0000400000000000700343801a0034000080000000008e39c071ce03800701c0100000000096580192c00c8019000020000000009a6802a34015002a000040000000009c700303801800300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480082400400080000000000000000000000000000000000000000000000600203001000200000000000003f00000000000000000000f00007803f000000000000003f0000f00007803f000000000000003f0000f00003800700000000000000070000100005801800000000000000180000000006802a000000000000002a00004000070030000000000000003000000003e001ff0000000000ff80000007f001e0003f00000000001f80000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e7803f00000003c01f803f0000f008e3800700000001c00380070000100965801800000002c00c001800000009a6802a000000034015002a00004009c7003400000003801a00340000800ce39c0700000001ce03800701c0100965801900000002c00c801900002009a6802a000000034015002a00004009c700300000000380180030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092480080000000240040008000000000000000000000000000000000000098600200000000300100020000000f00001ff00001ff0000000000007f00000003f000003f0000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f007803f007802f00000003f0000f4700380070038007000000007000014b00580180058018000000018000004d006802a006802a00000002a000044e0070034007003400000003400008000039c070039c0700000000701c0100005801900580190000000190000200006802a006802a00000002a000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480080048008000000008000000000000000000000000000000000000000600200060020000000020000008f1e0001f1e0003f0001f80000000f870e000070e00007000038000000019b36000d836000d80006c0000000009d3a0016a3a0016a000b50000000249e3c001b43c001b4000da000000008870e000070e00007000038000000018b160001916000190000c8000000028d1a0002a1a0002a000150000000048e1c000301c00030000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008912000081200008000040000000000000000000000000000000000000008c1800020180002000010000000000c78e380078e3800718003800700001cb965801996480192c00c801900002cd9a6802a9a6802a34015002a00004ce9c700349c700243801a003400008c3861800086180000c000000000000c58a280028a2800214001000200000c68c300048c3000418002000400000c99248008924800824004000800000ca9450010945001028008001000000cc9860020986002030010002000000e3c618c01c618c010c600800100000e5ca29402ca2940214a01000200800e6cc31800cc3180018c00000000000c99248008924800824004000800000ca9450010945001028008001000000cc9860020986002030010002000000c18208000820800004000000000000000000000000000000000000000000c48820000882000010000000000000c89040000904000020000000000000
def rsourceMask10 : Nat := 0x233f0282f00000000000000000000000000034f00000000000000000000002480000000000000000000000000020340c008000000000000000000000018700071000000000000000000000029800000000000000000000000000232a0202400000000000000000000023b000100000000000000017f0000000000002f00000000000e836a00000036a00224000000000016b42a00000242a0a80400000000000394070000000070080100000000000d80580000002580000000000000000eb56a00000236a0a8240000000000073030000002030080000000000001a0036a001b50000002a40000000001e0003f0161f80000640f00000000026001c7000e380000007100000000000002d80016c000000180000000000120036a000150000002a40000000001400030000d8000000000000000000000000000000000000000000000000aaa8142540a10142000200000000000000000641040248000800000000001ae816a740b5036a000a400000000098e012070190032000200000000000ce39c079ce039c0701c01000000000965a4192d60c801906002000000000006b42a00000202a0a8040000000000000000b9c1a30340c00800000000000980c04c06000c00000000000000000a954214a2111420082000000000000310041880000040000000000000000c000020000020000000000000000005001068048029000000000000000014200021000220000000000000000000000000000000007c0f00000000000000000000002d9000020000000000000000000002020080000000000000000000000000c07004010000000000000000000002a1806000000000000000000000000232a028040000000000000000000002030040000036002d900000000016c800000192005c03834000000001c1a00000d008006e01d870000000006e380000044100360029800000000014c800000102001a0032a000000001215000002204007c039b00000000015d800000400000000000000000000000000000000000a6980c100000004c06080c10001000b6d80d900000006c16c82d80000200000000000000006400402480000000b4d009000000006804802900000000cd31804000000098c0218040100000d45281000000002940820100400000006202000000000000020200800000dd73834000000039c1a20340c00000e798c8000000004c660008000000008aa810200000009420105020000000cd3080400000009840008040000000b0c000000000002100022000000000f4d289000000006944822900400000d0c00000000000210002200000001f00003ff00001ff000000000003ff2d000342a000342a0000000000a804260001c070001c0700000000001c0100000005800000590000000000000200000116a000356a0000000000a8a400000383000038300000000000c0000000000000000000000000000000004700b81870038007000000187000410000d82d900000000000002d90008200000000000e816a00000036a000244e00f01b400f01340000001b40000845012940201294020000014020080049014a408004a4080000024080200045006b42a006b42a00000302a0a804000162020000000000000302008000420018c000018000000000000000004400280020129402000001402008000001318000131800000001800000000000c000000c020000000220000000000052810005001000000201004000000040000004200000000200000000000000000000000000000000000000972e001c72e001c7000e38000000710036002d900000000016c8000001820000000003a0036a001b50000002a49e3c003b43c003b4001da000000248a74e01c074e01c0700e03800001c018b160001956024190120c8000020022d000342a000342a0000000000a804005c03834000000001c1a00000d0089326000c026000c100060800000010950a011424a0154200a21000000820a64c018044c0180400c000000010009810002001000200000000000000008a3400090140001000048000000000a8500000050020000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6980c100000004c06080c100010000000000aaa8142540a1014200020d68cb01048cb01041800201040000000000000000000006000002000000000b4d029000000006804802900010000000000090c000060000020000000e3c718c01c718c018c60084010040065012940201294020000014020080000cd31804000000098c0218040000048004200000420000000020000000000d4528100000000a9408281004000000042000000000000000200000000d0a080000a08000000000000000000c2c410800841000008400000000000c08000000c10000080000000000000c8f0c0000904000021000220000000
def guardsMask10 : Nat := 0x233f0282f000000000000000003fff80000034f00000000000000007c1ff83ff0037f0000000000000000bde1fa43f0ec0f0000000000000000deee38187000710000000000000000ef76c8298000000000000000000000f7bb5232a020240000000000000000fbdda23b000100000000000000017f0000000000002f00000000000f83ff0000003ff0037f000000000017bc3f000002c3f0fc0f00000000000394070000000070080100000000000d80580000002580000000000000000eb56a00000236a0a8240000000000073030000002030080000000000001e003ff001ff8000003ff0000000001e0003f0161f80000640f00000000026001c7000e380000007100000000000002d80016c000000180000000000120036a000150000002a40000000001400030000d80000000000000000009e7803f3c01f803f0000f000000000aeb81c75c0e381c700071000000000b6d82d96c14c82d9001920000000001ae816a740b5036a000a40000000009cf01b4781da03b400348000000000ce39c079ce039c0701c01000000000965a4192d60c801906002000000000da6b42ab5a15202a0a804000000000dd73834b9c1a30340c00800000000000980c04c06000c00000000000000000a954214a2111420082000000000000310041880000040000000000000002c844824224064812080000000000005001068048029000000000000000096312031890332048200000007fff000000000000000007c0f0000f83ff00000000000003ff0026f00017bc3f0000000000002c3f0fc0f0001bddc70000000000000c07004010001deed90000000000002a18060000001ef76a000000000000232a028040001f7bb4000000000000203004000003e003ff0000000001ff8000003ff005e03c3f000000001e1f80000fc0f006e01d870000000006e380000044100360029800000000014c800000102001a0032a000000001215000002204007c039b00000000015d8000004000009e7803f00000003c01f803f0000f00aeb81c700000005c0e381c70007100b6d80d900000006c16c82d80000200bae836a000000074095036a0022400bcf01b40000000780da03b40024800cf39c0700000009ce039c0701c0100d65ac1900000002d60ca4190640200da6a42a0000000b5a15242a0a80400dd73834000000039c1a20340c00000e798c8000000004c660008000000008aa810200000009420105020000000cd3080400000009840008040000000b2c844800000002522426481208000f4d289000000006944822900400000d8e11200000000318903320482001f00003ff00001ff000000000003ff2f0003c3f0003c3f0000000000fc0f260001c070001c0700000000001c0100000005800000590000000000000200000116a000356a0000000000a8a400000383000038300000000000c0004f007803f007803f00000003f0000f4700b81870038007000000187000415b00d82d900d82d90000002d9000825d00e836a00e816a00000036a000244e00f01b400f01340000001b400008470139c070139c07000001c0701c014b015ac19005ac19000002c190640245006b42a006b42a00000302a0a8046e017283401738340000038340d008420018c000018000000000000000004400280020129402000001402008000001318000131800000001800000000100c844800c8648000002648120800000528100050010000002010040000400611200063120000003120482008f1e0003f1e0003f0001f80000000f972e001c72e001c7000e38000000719b36002d936002d90016c8000001829d3a0036a3a0036a001b50000002a49e3c003b43c003b4001da000000248a74e01c074e01c0700e03800001c018b160001956024190120c800002002ad5a0342a5a0342a01a1500000a804ae5c038345c0383401c1a00000d0089326000c026000c100060800000010950a011424a0154200a21000000820a64c018044c0180400c000000010009912006481200648002240000120808a3400090140001000048000000000ac5801120580312001890000048200c78e380078e380071c003800700001cb965801996580192c00c801900002cd9a6802a9a6802a34015002a00004ce9c700349c700343801a003400008d3a6980c1a6980c14c06080c100010d5aaa8142aaa8142540a1014200020d68cb01048cb010418002010400000d9b2c8248b2c824864024024800080dab4d0290b4d029068048029000100dcb8e032098e012070090032000200e3c718c01c718c018c600840100400e5cb29402cb2940294a01140200800e6cd31804cd3180498c02180400000c9d24a408d24a408a5204240802000ead452810d552810a9408281004000ecd863020d963020b1810302008000d1a288440a28844004220044010000c2c410800841000008400000000000c48821100c92110090880110040000c8f0c0000904000021000220000000
def blocksMask10 : Nat := 0x7ec0fdff00000000000000000000000000fff8000000000000000000000002400008000000000000000000000038000d0000000000000000000000005cc071c700000000000000000000006ec1b65900000000000000000000007640d88a00000000000000000000007a84ed3480000000000007e80000000000ffff00000000000080200000000240002a000000000001020000000034000880000000000001849c0000005dc071c700000000000186ec1000006ec1b659000000000001cf762000007640d8aa00000000000187b84000007b80ed3480000000003800200001000000000800000000004003c0000e0000000fc000000000006805dc202ee0000071c700000000004006e00037040000b6580000000000680760003ba00000da8000000000006007b8403d820000ed348000000000000000000000000000000000000000aa80140400a0004000020000000000000000040020024000000000000000b880200401800240000a0000000000b080300401800200002000000000004100000000001c00000000000000004102c00806002c0004400000000000010340000000340008800000000000000000080c0038040d0080000000006184cc0c26604cc030410000000000eb84140c28a0544050820000000000ed84980c2cc0598061040000000000e186200c3100620080000000000000e586a80c35406a80a4100000000000f186200c21006200800000000000000000000000000000fdff000000000000000000000002c0001900000000000000000000003000080000000000000000000000005dc0700700000000000000000000006ec1b45920000000000000000000007240d8aa00000000000000000000007b80ed348000000200000000000000000000180004003000000000000c0000000d0000064054c0000000002ca0000071c70004006c410000000036200000b6590006007400000000002b200000d88a0006007a04000000002d820000ed3480000000000000000000000000000000020000c000000004002000c00001000200004100000004010002c10019200000000000000004002002400000000200028000000004014002800010000000000000000008000018000000000410280000000008040028000400000000300000000000000020000800000410200000000000080238040d0080061044c10000000c2060ccc1304100061051400000000420a05040508200020851800000000428c25980610400061060000000000c2100620080000006506a900000000ca5406a90a41000061062000000000421006200800001000000000000200000000000003802d0003400000340000000000008800310005dc00005dc200000000071c703b0006ec00006e80000000000b65903d00076400007600000000000d8aa0300007b800007b80000000000ed3400000000000000000000000000000001000001c000801c00000001c0000700000002c000000000000002c1001920000000000080340000000240002a01000003800080380000000280003406101000000100000000001000000006801024000102400000002400000006901024000102000000003000088000000030000000000000002000080003001844c10184cc1000004cc1304103101855400184140000004140500201001a41800184180000005980600407801062000186200000006200800003a0186a800186a80000006a80a41003801862000186200000006200800000000000000000000000000000000001020000402000080000a0000000070000000001000000000100000000192000000000000020000100000000200000000200000020000100000000140204001400400080000800000001c00204002c004002c0001600000004400200003400000240000000000008800004003804000000000c0200000d008306404cc16004cc0026600000304103060054406004502028a0000050820306405980600598002cc2000061040204006200400620003100000080000306006a006006a80035000000a41003060062006006200021000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000c100000004006080c1000100000000002080100400a00040000201020801802080180400c00080000400000000000000000401000200000000020002000000000401000280001000000000002080200401000200000000001000000100000800000800004000001000000100000000000400000000001000000000000000021804010002001020000102000000002000000000041020000000000800002800040000001020000000000000002000000003061040006184000c20004000000003061840806184880c20404880200001021840002184000c20004000000003061062006186200c2100620080000
private def keMask10 : Nat := 0x20000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000020000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c00000000000000000000000000001000000000000000000000000000001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000100000000100000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000400000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem own_first (b g : CellSet) : Rules.own ⟨b, g, .first⟩ = b := rfl
theorem opp_first (b g : CellSet) : Rules.opponent ⟨b, g, .first⟩ = g := rfl
theorem own_second (b g : CellSet) : Rules.own ⟨b, g, .second⟩ = g := rfl
theorem opp_second (b g : CellSet) : Rules.opponent ⟨b, g, .second⟩ = b := rfl

theorem rmem_other_eq (x : Board) : RMemory.other x = Rules.opponent x := by
  rcases x with ⟨_, _, tu⟩; cases tu <;> rfl

theorem immediate_eq10 (x : Board) :
    RMemory.immediate x = XFoundation.Fast10.imm10 (Rules.own x).encode (Rules.opponent x).encode := by
  rw [XFoundation.Fast10.immediate_eq]
  rcases x with ⟨_, _, tu⟩; cases tu <;> rfl

theorem own_opp_decodeNext {t : Board} {tu : Player} {p : Nat × Nat × Bool}
    (h1 : t.turn = tu.other)
    (h2 : t.black.encode = if tu == .first then p.1 else p.2.1)
    (h3 : t.gray.encode = if tu == .first then p.2.1 else p.1) :
    (Rules.own t).encode = p.2.1 ∧ (Rules.opponent t).encode = p.1 := by
  unfold Rules.own Rules.opponent
  rw [h1]
  cases tu with
  | first => simp at h2 h3; exact ⟨h3, h2⟩
  | second => simp at h2 h3; exact ⟨h2, h3⟩

theorem or_and48_eq_zero (u v : Nat) :
    ((u ||| v) &&& 48 == 0) = ((u &&& 48 == 0) && (v &&& 48 == 0)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hbit : ∀ (x : Nat), x &&& 48 = 0 ↔ ∀ k, x.testBit k = true → (48 : Nat).testBit k = false := by
    intro x
    constructor
    · intro h k hx
      have hk := congrArg (fun n => n.testBit k) h
      simp [Nat.testBit_and, hx] at hk
      exact hk
    · intro h
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hx : x.testBit k with
      | false => rfl
      | true => rw [h k hx]; rfl
  rw [hbit, hbit, hbit]
  constructor
  · intro h
    exact ⟨fun k hu => h k (by simp [Nat.testBit_or, hu]),
           fun k hv => h k (by simp [Nat.testBit_or, hv])⟩
  · rintro ⟨h1, h2⟩ k huv
    rw [Nat.testBit_or, Bool.or_eq_true] at huv
    rcases huv with hu | hv
    · exact h1 k hu
    · exact h2 k hv

def c0_10 (own opp : Nat) : Bool :=
  XFoundation.Fast10.imm10 own opp || XFoundation.Fast10.bothCenters10 own

private def excSeeds10 : List (Nat × Nat) := [(265, 548), (145, 548), (161, 88)]
private def bridgeSeeds10 : List (Nat × Nat) := [(21, 98), (21, 224), (515, 352)]

private def rSourceAdmitted10 (bm gm : Nat) : Bool :=
  if XFoundation.Fast10.inOrbit10 bridgeSeeds10 bm gm then true
  else if XFoundation.Fast10.imm10 bm gm || XFoundation.Fast10.bothCenters10 bm ||
      XFoundation.Fast10.bothCenters10 gm then false
  else
    let vc := XFoundation.Fast10.victimsCount10 bm gm
    let scG := XFoundation.Fast10.safeCenter10 gm bm
    if 2 ≤ vc then false
    else if scG then decide (2 ≤ XFoundation.Fast10.answerCount10 bm gm)
    else !XFoundation.Fast10.inOrbit10 excSeeds10 bm gm && XFoundation.Fast10.hasAnswer10 bm gm

private def rSourceAdmittedFast10 (msteps : List XFoundation.Fast10.MoverStep10) (bm gm : Nat) : Bool :=
  if XFoundation.Fast10.inOrbit10 bridgeSeeds10 bm gm then true
  else if XFoundation.Fast10.imm10 bm gm || XFoundation.Fast10.bothCenters10 bm ||
      XFoundation.Fast10.bothCenters10 gm then false
  else
    let vc := XFoundation.Fast10.victimsCount10 bm gm
    let scG := c1Mask10.testBit (fastIdx10 gm bm)
    if 2 ≤ vc then false
    else
      let succs := XFoundation.Fast10.succsFrom msteps bm gm
      if scG then
        decide (2 ≤ (succs.eraseDups.filter fun p =>
          p.2.2 && !XFoundation.Fast10.imm10 p.2.1 p.1 &&
          !XFoundation.Fast10.bothCenters10 p.2.1 &&
          !c1Mask10.testBit (fastIdx10 p.2.1 p.1)).length)
      else
        !XFoundation.Fast10.inOrbit10 excSeeds10 bm gm &&
        succs.any fun p =>
          p.2.2 && !XFoundation.Fast10.imm10 p.2.1 p.1 &&
          !XFoundation.Fast10.bothCenters10 p.2.1 &&
          !c1Mask10.testBit (fastIdx10 p.2.1 p.1)

private theorem rSource_admitted_eq10 (s : Rules.Position) (hlive : Rules.liveBoard s.val = true)
    (ht : s.val.turn = .first) :
    RSource.admitted s.val = rSourceAdmitted10 s.val.black.encode s.val.gray.encode := by
  have hsafe (t : Board) (htlive : Rules.liveBoard t = true) :
      RSource.safeCenter t = XFoundation.Fast10.safeCenter10 (Rules.own t).encode (Rules.opponent t).encode := by
    unfold RSource.safeCenter RSource.targets RSource.moverCenters
    simp only [dite_eq_left htlive]
    exact XFoundation.Fast10.safeCenter10_eq
      ⟨t, by simp only [Rules.validBoard, htlive, Bool.true_or]⟩ htlive
  have hscG : RSource.safeCenter (Rules.flipBoard s.val) =
      XFoundation.Fast10.safeCenter10 s.val.gray.encode s.val.black.encode := by
    have hfl : Rules.liveBoard (Rules.flipBoard s.val) = true := hlive
    rw [hsafe _ hfl]
    simp [Rules.flipBoard, Rules.own, Rules.opponent, ht, Player.other]
  have hvac : (RSource.victims s.val).length =
      XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode :=
    XFoundation.Fast10.victimsCount10_eq s.val.black s.val.gray
  have hanc : RSource.answerCount s.val =
      XFoundation.Fast10.answerCount10 s.val.black.encode s.val.gray.encode := by
    unfold RSource.answerCount RSource.answers RSource.targets
    simp only [dite_eq_left hlive]
    exact XFoundation.Fast10.answerCount10_eq s hlive ht RSource.safeCenter hsafe
  have hexc : RSource.isException s.val =
      XFoundation.Fast10.inOrbit10 excSeeds10 s.val.black.encode s.val.gray.encode := by
    unfold RSource.isException RSource.inOrbit
    rw [XFoundation.Fast10.inOrbit10_eq RSource.exceptionSeeds s.val (by
      intro sd hsd; simp [RSource.exceptionSeeds] at hsd
      rcases hsd with rfl | rfl | rfl <;> exact ht.symm)]
    have hseeds : RSource.exceptionSeeds.map (fun sd => (sd.black.encode, sd.gray.encode)) =
        excSeeds10 := by decide
    rw [hseeds]
  have hbr : RSource.bridge s.val =
      XFoundation.Fast10.inOrbit10 bridgeSeeds10 s.val.black.encode s.val.gray.encode := by
    unfold RSource.bridge RSource.inOrbit
    rw [XFoundation.Fast10.inOrbit10_eq RSource.bridgeSeeds s.val (by
      intro sd hsd; simp [RSource.bridgeSeeds] at hsd
      rcases hsd with rfl | rfl | rfl <;> exact ht.symm)]
    have hseeds : RSource.bridgeSeeds.map (fun sd => (sd.black.encode, sd.gray.encode)) =
        bridgeSeeds10 := by decide
    rw [hseeds]
  unfold RSource.admitted rSourceAdmitted10
  simp only [hlive, ht, beq_self_eq_true, Bool.true_and, hbr]
  cases XFoundation.Fast10.inOrbit10 bridgeSeeds10 s.val.black.encode s.val.gray.encode with
  | true => simp
  | false =>
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    unfold RSource.r0 RSource.category RSource.w0 RSource.l0
    simp only [hlive, ht, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, XFoundation.Fast10.immediate_eq, XFoundation.Fast10.bothCenters_eq]
    cases (XFoundation.Fast10.imm10 s.val.black.encode s.val.gray.encode ||
        XFoundation.Fast10.bothCenters10 s.val.black.encode) with
    | true => simp
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      cases XFoundation.Fast10.bothCenters10 s.val.gray.encode with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : (!(RSource.victims s.val).isEmpty) =
            (XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode != 0) := by
          rw [← hvac]; cases RSource.victims s.val <;> rfl
        rw [hvac, hne, hscG]
        by_cases h2 : 2 ≤ XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          cases (XFoundation.Fast10.victimsCount10 s.val.black.encode s.val.gray.encode != 0) <;>
          cases XFoundation.Fast10.safeCenter10 s.val.gray.encode s.val.black.encode <;>
          simp only [↓reduceIte, Bool.false_eq_true, hexc, hanc, XFoundation.Fast10.one_le_answerCount10_eq]

private theorem encode_mem_tripleMasks {s : CellSet} (h : Rules.count s = 3) :
    s.encode ∈ XFoundation.Fast10.tripleMasks := by
  have hm := XFoundation.triple_cover s h
  rw [← XFoundation.Fast10.triples_map_encode]
  exact List.mem_map.mpr ⟨s, hm, rfl⟩

theorem live_own_opp_mem {x : Board} (hlive : Rules.liveBoard x = true) :
    (Rules.own x).encode ∈ XFoundation.Fast10.tripleMasks ∧
    (Rules.opponent x).encode ∈ XFoundation.Fast10.tripleMasks ∧
    XFoundation.Fast10.live10 (Rules.own x).encode (Rules.opponent x).encode = true := by
  have hl := hlive
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at hl
  have hb := encode_mem_tripleMasks hl.1.2
  have hg := encode_mem_tripleMasks hl.2
  rw [XFoundation.Fast10.liveBoard_eq] at hlive
  rcases x with ⟨bl, gr, tn⟩
  cases tn with
  | first => exact ⟨hb, hg, hlive⟩
  | second =>
    simp only [Rules.own, Rules.opponent, XFoundation.Fast10.live10, Bool.and_eq_true, beq_iff_eq] at hlive ⊢
    exact ⟨hg, hb, ⟨by rw [Nat.and_comm]; exact hlive.1.1, hlive.2⟩, hlive.1.2⟩

private theorem colexRank10_inj_ok :
    (XFoundation.Fast10.tripleMasks.all fun m1 =>
      XFoundation.Fast10.tripleMasks.all fun m2 =>
        (XFoundation.Fast10.colexRank10 m1 == XFoundation.Fast10.colexRank10 m2) == (m1 == m2)) = true := by
  decide +kernel

theorem fastIdx10_inj {o1 w1 o2 w2 : Nat}
    (ho1 : o1 ∈ XFoundation.Fast10.tripleMasks) (hw1 : w1 ∈ XFoundation.Fast10.tripleMasks)
    (ho2 : o2 ∈ XFoundation.Fast10.tripleMasks) (hw2 : w2 ∈ XFoundation.Fast10.tripleMasks)
    (heq : fastIdx10 o1 w1 = fastIdx10 o2 w2) : o1 = o2 ∧ w1 = w2 := by
  have h1 := XFoundation.Fast10.colexRank10_lt hw1
  have h2 := XFoundation.Fast10.colexRank10_lt hw2
  unfold fastIdx10 at heq
  have hr1 : XFoundation.Fast10.colexRank10 o1 = XFoundation.Fast10.colexRank10 o2 := by omega
  have hr2 : XFoundation.Fast10.colexRank10 w1 = XFoundation.Fast10.colexRank10 w2 := by omega
  have ho := List.all_eq_true.mp (List.all_eq_true.mp colexRank10_inj_ok o1 ho1) o2 ho2
  have hw := List.all_eq_true.mp (List.all_eq_true.mp colexRank10_inj_ok w1 hw1) w2 hw2
  simp only [hr1, hr2, beq_self_eq_true, Bool.true_beq, beq_iff_eq] at ho hw
  exact ⟨ho, hw⟩

def boardOrbitMask (bs : List Board) : Nat :=
  bs.foldl (fun acc x => acc ||| (1 <<< fastIdx10 (Rules.own x).encode (Rules.opponent x).encode)) 0

theorem orbitMask_testBit_iff (bs : List Board)
    (hlive : bs.all Rules.liveBoard = true)
    (hsym : ∀ x ∈ bs, x.swapColors ∈ bs)
    (x : Board) (hxl : Rules.liveBoard x = true) :
    (boardOrbitMask bs).testBit (fastIdx10 (Rules.own x).encode (Rules.opponent x).encode) =
      bs.contains x := by
  have aux : ∀ (l : List Board) (acc : Nat) (k : Nat),
      (l.foldl (fun a b => a ||| (1 <<< fastIdx10 (Rules.own b).encode (Rules.opponent b).encode)) acc).testBit k =
        (acc.testBit k || l.any (fun b => fastIdx10 (Rules.own b).encode (Rules.opponent b).encode == k)) := by
    intro l
    induction l with
    | nil => intro acc k; simp
    | cons hd tl ih =>
      intro acc k
      rw [List.foldl_cons, ih, List.any_cons, Nat.testBit_or, Bool.or_assoc]
      congr 1; congr 1
      rw [Nat.testBit_shiftLeft]
      by_cases hle : fastIdx10 (Rules.own hd).encode (Rules.opponent hd).encode ≤ k
      · by_cases heq : fastIdx10 (Rules.own hd).encode (Rules.opponent hd).encode = k
        · subst heq; simp
        · have hne : k - fastIdx10 (Rules.own hd).encode (Rules.opponent hd).encode ≠ 0 := by omega
          have hlt : 1 < 2 ^ (k - fastIdx10 (Rules.own hd).encode (Rules.opponent hd).encode) := by
            cases hm : (k - fastIdx10 (Rules.own hd).encode (Rules.opponent hd).encode) with
            | zero => exact False.elim (hne hm)
            | succ n =>
              have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
              rw [Nat.pow_succ]; omega
          simp [hle, Nat.testBit_lt_two_pow hlt, beq_false_of_ne heq]
      · have hne : fastIdx10 (Rules.own hd).encode (Rules.opponent hd).encode ≠ k := by omega
        simp [hle, beq_false_of_ne hne]
  unfold boardOrbitMask
  rw [aux]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.contains_iff_mem, beq_iff_eq]
  obtain ⟨hxo, hxw, _⟩ := live_own_opp_mem hxl
  constructor
  · rintro ⟨b, hb, hidx⟩
    have hbl := List.all_eq_true.mp hlive b hb
    obtain ⟨hbo, hbw, _⟩ := live_own_opp_mem hbl
    obtain ⟨heo, hew⟩ := fastIdx10_inj hbo hbw hxo hxw hidx
    have heo' : Rules.own b = Rules.own x := CellSet.encode_injective heo
    have hew' : Rules.opponent b = Rules.opponent x := CellSet.encode_injective hew
    rcases b with ⟨bbl, bgr, btn⟩
    rcases x with ⟨xbl, xgr, xtn⟩
    cases btn <;> cases xtn
    · change bbl = xbl at heo'; change bgr = xgr at hew'
      subst heo' hew'; exact hb
    · change bbl = xgr at heo'; change bgr = xbl at hew'
      subst heo' hew'; exact hsym _ hb
    · change bgr = xbl at heo'; change bbl = xgr at hew'
      subst heo' hew'; exact hsym _ hb
    · change bgr = xgr at heo'; change bbl = xbl at hew'
      subst heo' hew'; exact hb
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem swap_mem_orbit (r x : Board) (hx : x ∈ orbit r) : x.swapColors ∈ orbit r := by
  have himg : ∀ (y : Board), y ∈ orbit r ↔ ∃ f ∈ Frame4.all, ∃ c : Bool, BoardImages.img f c r = y := by
    intro y
    unfold orbit BoardImages.imgs
    simp only [Frame4.all, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Bool.exists_bool, BoardImages.img, transform_I]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  obtain ⟨f, hf, c, rfl⟩ := (himg x).mp hx
  apply (himg _).mpr
  refine ⟨f, hf, !c, ?_⟩
  rcases r with ⟨rb, rg, rt⟩
  cases c <;> cases rt <;> rfl

theorem swap_mem_orbits (rs : List Board) (x : Board) (hx : x ∈ orbits rs) :
    x.swapColors ∈ orbits rs := by
  obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨r, hr, swap_mem_orbit r x hxr⟩

private theorem keMask10_eq_build : keMask10 = boardOrbitMask (orbits kE) := by decide +kernel
private theorem ke_live_ok : (orbits kE).all Rules.liveBoard = true := by decide +kernel

private theorem ke_contains_eq (x : Board) (hlive : Rules.liveBoard x = true) :
    (orbits kE).contains x = keMask10.testBit (fastIdx10 (Rules.own x).encode (Rules.opponent x).encode) := by
  rw [keMask10_eq_build, orbitMask_testBit_iff (orbits kE) ke_live_ok (swap_mem_orbits kE) x hlive]

private def checkC1Chunk (k : Nat) : Bool :=
  ((XFoundation.Fast10.tripleMasks.drop (10 * k)).take 10).all fun own =>
    let msteps := XFoundation.Fast10.moverStepsOf own
    XFoundation.Fast10.tripleMasks.all fun opp =>
      if !XFoundation.Fast10.live10 own opp then true
      else
        let idx := fastIdx10 own opp
        let succs := XFoundation.Fast10.succsFrom msteps own opp
        let c1v := succs.any fun p => p.2.2 && XFoundation.Fast10.bothCenters10 p.1 && !XFoundation.Fast10.imm10 p.2.1 p.1
        c1Mask10.testBit idx == c1v

private theorem c1c_0 : checkC1Chunk 0 = true := by decide +kernel
private theorem c1c_1 : checkC1Chunk 1 = true := by decide +kernel
private theorem c1c_2 : checkC1Chunk 2 = true := by decide +kernel
private theorem c1c_3 : checkC1Chunk 3 = true := by decide +kernel
private theorem c1c_4 : checkC1Chunk 4 = true := by decide +kernel
private theorem c1c_5 : checkC1Chunk 5 = true := by decide +kernel
private theorem c1c_6 : checkC1Chunk 6 = true := by decide +kernel
private theorem c1c_7 : checkC1Chunk 7 = true := by decide +kernel
private theorem c1c_8 : checkC1Chunk 8 = true := by decide +kernel
private theorem c1c_9 : checkC1Chunk 9 = true := by decide +kernel
private theorem c1c_10 : checkC1Chunk 10 = true := by decide +kernel
private theorem c1c_11 : checkC1Chunk 11 = true := by decide +kernel

private def checkRSGuardsChunk (k : Nat) : Bool :=
  ((XFoundation.Fast10.tripleMasks.drop (10 * k)).take 10).all fun own =>
    let msteps := XFoundation.Fast10.moverStepsOf own
    XFoundation.Fast10.tripleMasks.all fun opp =>
      if !XFoundation.Fast10.live10 own opp then true
      else
        let idx := fastIdx10 own opp
        let rsv := rSourceAdmittedFast10 msteps own opp
        let gv := c0_10 own opp || c1Mask10.testBit idx || rsv
        (rsourceMask10.testBit idx == rsv) &&
        (guardsMask10.testBit idx == gv)

private theorem rg_0 : checkRSGuardsChunk 0 = true := by decide +kernel
private theorem rg_1 : checkRSGuardsChunk 1 = true := by decide +kernel
private theorem rg_2 : checkRSGuardsChunk 2 = true := by decide +kernel
private theorem rg_3 : checkRSGuardsChunk 3 = true := by decide +kernel
private theorem rg_4 : checkRSGuardsChunk 4 = true := by decide +kernel
private theorem rg_5 : checkRSGuardsChunk 5 = true := by decide +kernel
private theorem rg_6 : checkRSGuardsChunk 6 = true := by decide +kernel
private theorem rg_7 : checkRSGuardsChunk 7 = true := by decide +kernel
private theorem rg_8 : checkRSGuardsChunk 8 = true := by decide +kernel
private theorem rg_9 : checkRSGuardsChunk 9 = true := by decide +kernel
private theorem rg_10 : checkRSGuardsChunk 10 = true := by decide +kernel
private theorem rg_11 : checkRSGuardsChunk 11 = true := by decide +kernel

private theorem all_of_chunks12 (p : Nat → Bool)
    (h0 : ((XFoundation.Fast10.tripleMasks.drop 0).take 10).all p = true)
    (h1 : ((XFoundation.Fast10.tripleMasks.drop 10).take 10).all p = true)
    (h2 : ((XFoundation.Fast10.tripleMasks.drop 20).take 10).all p = true)
    (h3 : ((XFoundation.Fast10.tripleMasks.drop 30).take 10).all p = true)
    (h4 : ((XFoundation.Fast10.tripleMasks.drop 40).take 10).all p = true)
    (h5 : ((XFoundation.Fast10.tripleMasks.drop 50).take 10).all p = true)
    (h6 : ((XFoundation.Fast10.tripleMasks.drop 60).take 10).all p = true)
    (h7 : ((XFoundation.Fast10.tripleMasks.drop 70).take 10).all p = true)
    (h8 : ((XFoundation.Fast10.tripleMasks.drop 80).take 10).all p = true)
    (h9 : ((XFoundation.Fast10.tripleMasks.drop 90).take 10).all p = true)
    (h10 : ((XFoundation.Fast10.tripleMasks.drop 100).take 10).all p = true)
    (h11 : ((XFoundation.Fast10.tripleMasks.drop 110).take 10).all p = true) :
    XFoundation.Fast10.tripleMasks.all p = true := by
  have hlen : XFoundation.Fast10.tripleMasks.length = 120 := by decide
  have step (n : Nat)
      (ht : ((XFoundation.Fast10.tripleMasks.drop n).take 10).all p = true)
      (hd : (XFoundation.Fast10.tripleMasks.drop (n + 10)).all p = true) :
      (XFoundation.Fast10.tripleMasks.drop n).all p = true := by
    have hs := (List.take_append_drop 10 (XFoundation.Fast10.tripleMasks.drop n)).symm
    rw [List.drop_drop, Nat.add_comm] at hs
    rw [Nat.add_comm] at hd
    rw [hs, List.all_append, ht, hd]; rfl
  have c12 : (XFoundation.Fast10.tripleMasks.drop 120).all p = true := by
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  exact step 0 h0 (step 10 h1 (step 20 h2 (step 30 h3 (step 40 h4 (step 50 h5
    (step 60 h6 (step 70 h7 (step 80 h8 (step 90 h9 (step 100 h10 (step 110 h11 c12)))))))))))

private theorem safeCenter10_eq_c1Mask {own opp : Nat}
    (ho : own ∈ XFoundation.Fast10.tripleMasks) (hw : opp ∈ XFoundation.Fast10.tripleMasks)
    (hl : XFoundation.Fast10.live10 own opp = true) :
    c1Mask10.testBit (fastIdx10 own opp) = XFoundation.Fast10.safeCenter10 own opp := by
  have hall := all_of_chunks12 _ c1c_0 c1c_1 c1c_2 c1c_3 c1c_4 c1c_5 c1c_6 c1c_7 c1c_8 c1c_9 c1c_10 c1c_11
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall own ho) opp hw
  rw [XFoundation.Fast10.succsFrom_eq] at h1
  simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h1
  exact h1

private theorem rSourceAdmittedFast10_eq {bm gm : Nat}
    (hb : bm ∈ XFoundation.Fast10.tripleMasks) (hg : gm ∈ XFoundation.Fast10.tripleMasks)
    (hl : XFoundation.Fast10.live10 bm gm = true) :
    rSourceAdmittedFast10 (XFoundation.Fast10.moverStepsOf bm) bm gm = rSourceAdmitted10 bm gm := by
  have hlgb : XFoundation.Fast10.live10 gm bm = true := by
    simp only [XFoundation.Fast10.live10, Bool.and_eq_true, beq_iff_eq] at hl ⊢
    exact ⟨⟨by rw [Nat.and_comm]; exact hl.1.1, hl.2⟩, hl.1.2⟩
  have hscG : c1Mask10.testBit (fastIdx10 gm bm) = XFoundation.Fast10.safeCenter10 gm bm :=
    safeCenter10_eq_c1Mask hg hb hlgb
  have hchild : ∀ p ∈ XFoundation.Fast10.succs10 bm gm,
      (p.2.2 && !XFoundation.Fast10.imm10 p.2.1 p.1 &&
        !XFoundation.Fast10.bothCenters10 p.2.1 && !c1Mask10.testBit (fastIdx10 p.2.1 p.1)) =
      (p.2.2 && !XFoundation.Fast10.imm10 p.2.1 p.1 &&
        !XFoundation.Fast10.bothCenters10 p.2.1 && !XFoundation.Fast10.safeCenter10 p.2.1 p.1) := by
    intro p hp
    cases hp22 : p.2.2 with
    | false => rfl
    | true =>
      have hbd := XFoundation.Fast10.decodeNext_bounds (XFoundation.Fast10.tripleMasks_lt hb)
        (XFoundation.Fast10.tripleMasks_lt hg) hl .first hp
      have htlive : Rules.liveBoard (XFoundation.Fast10.decodeNext .first p) = true := by
        rw [hbd.2.1, hp22]
      obtain ⟨hto, htw⟩ := own_opp_decodeNext hbd.2.2.2.1 hbd.2.2.2.2.1 hbd.2.2.2.2.2
      obtain ⟨hmo, hmw, hml⟩ := live_own_opp_mem htlive
      rw [hto] at hmo hml
      rw [htw] at hmw hml
      rw [safeCenter10_eq_c1Mask hmo hmw hml]
  have hfilt : ((XFoundation.Fast10.succs10 bm gm).eraseDups.filter fun p =>
      p.2.2 && !XFoundation.Fast10.imm10 p.2.1 p.1 &&
        !XFoundation.Fast10.bothCenters10 p.2.1 && !c1Mask10.testBit (fastIdx10 p.2.1 p.1)).length =
      XFoundation.Fast10.answerCount10 bm gm := by
    unfold XFoundation.Fast10.answerCount10 XFoundation.Fast10.dedupSuccs10
    congr 1
    exact List.filter_congr fun p hp => hchild p (List.mem_eraseDups.mp hp)
  have hany : ((XFoundation.Fast10.succs10 bm gm).any fun p =>
      p.2.2 && !XFoundation.Fast10.imm10 p.2.1 p.1 &&
        !XFoundation.Fast10.bothCenters10 p.2.1 && !c1Mask10.testBit (fastIdx10 p.2.1 p.1)) =
      XFoundation.Fast10.hasAnswer10 bm gm := by
    unfold XFoundation.Fast10.hasAnswer10
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨p, hp, hq⟩ => ⟨p, hp, by rwa [← hchild p hp]⟩,
           fun ⟨p, hp, hq⟩ => ⟨p, hp, by rwa [hchild p hp]⟩⟩
  dsimp only [rSourceAdmittedFast10, rSourceAdmitted10]
  rw [XFoundation.Fast10.succsFrom_eq, hscG, hfilt, hany]

private theorem layer1_at {own opp : Nat}
    (ho : own ∈ XFoundation.Fast10.tripleMasks) (hw : opp ∈ XFoundation.Fast10.tripleMasks)
    (hl : XFoundation.Fast10.live10 own opp = true) :
    c1Mask10.testBit (fastIdx10 own opp) = XFoundation.Fast10.safeCenter10 own opp ∧
    rsourceMask10.testBit (fastIdx10 own opp) = rSourceAdmitted10 own opp ∧
    guardsMask10.testBit (fastIdx10 own opp) = (c0_10 own opp || c1Mask10.testBit (fastIdx10 own opp) || rsourceMask10.testBit (fastIdx10 own opp)) := by
  have hc1 := safeCenter10_eq_c1Mask ho hw hl
  have hall := all_of_chunks12 _ rg_0 rg_1 rg_2 rg_3 rg_4 rg_5 rg_6 rg_7 rg_8 rg_9 rg_10 rg_11
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall own ho) opp hw
  rw [rSourceAdmittedFast10_eq ho hw hl] at h1
  simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨hc1, h1.1, by rw [h1.1]; exact h1.2⟩

theorem c0_eq10 (x : Board) :
    c0 x = c0_10 (Rules.own x).encode (Rules.opponent x).encode := by
  unfold c0 c0_10
  rw [immediate_eq10, XFoundation.Fast10.bothCenters_eq]
  rcases x with ⟨bl, gr, tn⟩
  cases tn <;> rfl

theorem c1_eq_mask (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    StructuralClasses.c1 s = c1Mask10.testBit (fastIdx10 (Rules.own s.val).encode (Rules.opponent s.val).encode) := by
  obtain ⟨ho, hw, hl10⟩ := live_own_opp_mem hlive
  rw [(layer1_at ho hw hl10).1]
  unfold StructuralClasses.c1 XFoundation.Fast10.safeCenter10
  apply XFoundation.Fast10.any_successors_eq s hlive
  intro t p hp heq
  have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 s.val.turn hp
  rw [heq] at hb
  obtain ⟨hto, htw⟩ := own_opp_decodeNext hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  unfold safeEntry safeArrival
  change (Rules.boardWinner t.val == none && (RMemory.bothCenters (RMemory.other t.val) && !RMemory.immediate t.val)) = _
  rw [hb.2.2.1, rmem_other_eq, XFoundation.Fast10.bothCenters_eq, immediate_eq10, hto, htw]
  cases p.2.2 <;> simp

theorem protectedSource_eq_mask (x : Board) (hlive : Rules.liveBoard x = true) :
    RSource.protectedSource x.turn x = rsourceMask10.testBit (fastIdx10 (Rules.own x).encode (Rules.opponent x).encode) := by
  obtain ⟨ho, hw, hl10⟩ := live_own_opp_mem hlive
  rw [(layer1_at ho hw hl10).2.1]
  unfold RSource.protectedSource
  have hnl : Rules.liveBoard (Board.normalize x.turn x) = true := by
    rcases x with ⟨bl, gr, tn⟩
    cases tn with
    | first => exact hlive
    | second =>
      simp only [Board.normalize, Board.swapColors, XFoundation.Fast10.liveBoard_eq,
        XFoundation.Fast10.live10, Bool.and_eq_true, beq_iff_eq] at hlive ⊢
      exact ⟨⟨by rw [Nat.and_comm]; exact hlive.1.1, hlive.2⟩, hlive.1.2⟩
  have hnt : (Board.normalize x.turn x).turn = .first := (Board.normalize_turn x.turn x).mpr rfl
  have hadm := rSource_admitted_eq10
    ⟨Board.normalize x.turn x, by simp only [Rules.validBoard, hnl, Bool.true_or]⟩ hnl hnt
  dsimp only at hadm
  rw [hadm]
  rcases x with ⟨bl, gr, tn⟩
  cases tn <;> rfl

theorem guards_eq_mask (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    guards s = guardsMask10.testBit (fastIdx10 (Rules.own s.val).encode (Rules.opponent s.val).encode) := by
  obtain ⟨ho, hw, hl10⟩ := live_own_opp_mem hlive
  rw [(layer1_at ho hw hl10).2.2, ← c0_eq10, ← c1_eq_mask s hlive, ← protectedSource_eq_mask s.val hlive]
  rfl

private def checkBlocksChunk (k : Nat) : Bool :=
  ((XFoundation.Fast10.tripleMasks.drop (10 * k)).take 10).all fun own =>
    let msteps := XFoundation.Fast10.moverStepsOf own
    XFoundation.Fast10.tripleMasks.all fun opp =>
      if !XFoundation.Fast10.live10 own opp then true
      else
        let idx := fastIdx10 own opp
        let bv := !c0_10 own opp &&
          (XFoundation.Fast10.succsFrom msteps own opp).all fun p =>
            p.2.2 && guardsMask10.testBit (fastIdx10 p.2.1 p.1)
        blocksMask10.testBit idx == bv

private theorem blk_0 : checkBlocksChunk 0 = true := by decide +kernel
private theorem blk_1 : checkBlocksChunk 1 = true := by decide +kernel
private theorem blk_2 : checkBlocksChunk 2 = true := by decide +kernel
private theorem blk_3 : checkBlocksChunk 3 = true := by decide +kernel
private theorem blk_4 : checkBlocksChunk 4 = true := by decide +kernel
private theorem blk_5 : checkBlocksChunk 5 = true := by decide +kernel
private theorem blk_6 : checkBlocksChunk 6 = true := by decide +kernel
private theorem blk_7 : checkBlocksChunk 7 = true := by decide +kernel
private theorem blk_8 : checkBlocksChunk 8 = true := by decide +kernel
private theorem blk_9 : checkBlocksChunk 9 = true := by decide +kernel
private theorem blk_10 : checkBlocksChunk 10 = true := by decide +kernel
private theorem blk_11 : checkBlocksChunk 11 = true := by decide +kernel

private theorem blocks_layer_at {own opp : Nat}
    (ho : own ∈ XFoundation.Fast10.tripleMasks) (hw : opp ∈ XFoundation.Fast10.tripleMasks)
    (hl : XFoundation.Fast10.live10 own opp = true) :
    blocksMask10.testBit (fastIdx10 own opp) =
      (!c0_10 own opp &&
        (XFoundation.Fast10.succs10 own opp).all fun p =>
          p.2.2 && guardsMask10.testBit (fastIdx10 p.2.1 p.1)) := by
  have hall := all_of_chunks12 _ blk_0 blk_1 blk_2 blk_3 blk_4 blk_5 blk_6 blk_7 blk_8 blk_9 blk_10 blk_11
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall own ho) opp hw
  rw [XFoundation.Fast10.succsFrom_eq] at h1
  simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h1
  exact h1

theorem succ_live_of_not_imm {own opp : Nat} (ho : own < 1024) (hw : opp < 1024)
    (hl : XFoundation.Fast10.live10 own opp = true) (hni : XFoundation.Fast10.imm10 own opp = false)
    {p : Nat × Nat × Bool} (hp : p ∈ XFoundation.Fast10.succs10 own opp) : p.2.2 = true := by
  have hw1 := XFoundation.Fast10.winsInOne10_eq_imm10 ho hw hl
  rw [hni] at hw1
  unfold XFoundation.Fast10.winsInOne10 at hw1
  unfold XFoundation.Fast10.succs10 at hp
  cases hr : XFoundation.Fast10.rawSuccs10 own opp with
  | nil =>
    rw [hr] at hp; have := List.mem_singleton.mp hp; subst this; rfl
  | cons hd tl =>
    rw [hr] at hp hw1
    have hfalse := List.any_eq_false.mp hw1 p hp
    cases hp22 : p.2.2
    · simp [hp22] at hfalse
    · rfl

theorem blocks_eq_mask (u : Rules.Position) (hlive : Rules.liveBoard u.val = true) :
    blocks u = blocksMask10.testBit (fastIdx10 (Rules.own u.val).encode (Rules.opponent u.val).encode) := by
  obtain ⟨ho, hw, hl10⟩ := live_own_opp_mem hlive
  rw [blocks_layer_at ho hw hl10]
  unfold blocks
  rw [c0_eq10]
  cases hc0 : c0_10 (Rules.own u.val).encode (Rules.opponent u.val).encode with
  | true => rfl
  | false =>
    simp only [Bool.not_false, Bool.true_and]
    have hni : XFoundation.Fast10.imm10 (Rules.own u.val).encode (Rules.opponent u.val).encode = false := by
      unfold c0_10 at hc0
      cases hi : XFoundation.Fast10.imm10 (Rules.own u.val).encode (Rules.opponent u.val).encode
      · rfl
      · simp [hi] at hc0
    apply XFoundation.Fast10.all_successors_eq u hlive
    intro t p hp heq
    have hp22 := succ_live_of_not_imm (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 hni hp
    have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 u.val.turn hp
    rw [heq] at hb
    have htlive : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
    obtain ⟨hownT, hoppT⟩ := own_opp_decodeNext hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    rw [guards_eq_mask t htlive, hp22, Bool.true_and, hownT, hoppT]

private def checkERow10 (bm : Nat) : Bool :=
  if bm &&& 48 != 0 then true
  else
    let mstepsB := XFoundation.Fast10.moverStepsOf bm
    XFoundation.Fast10.tripleMasks.all fun gm =>
      if gm &&& 48 != 0 || !XFoundation.Fast10.live10 bm gm then true
      else
        let ok (own opp : Nat) (succs : List (Nat × Nat × Bool)) : Bool :=
          let ec := XFoundation.Fast10.imm10 own opp || keMask10.testBit (fastIdx10 own opp) ||
            succs.any fun p => p.2.2 && blocksMask10.testBit (fastIdx10 p.2.1 p.1)
          let ef := XFoundation.Fast10.imm10 own opp ||
            succs.all fun p => !(p.2.2 && ((p.1 ||| p.2.1) &&& 48 == 0) && keMask10.testBit (fastIdx10 p.2.1 p.1))
          ec && ef
        ok bm gm (XFoundation.Fast10.succsFrom mstepsB bm gm) &&
        ok gm bm (XFoundation.Fast10.succs10 gm bm)

private theorem eRow_check_all :
    XFoundation.Fast10.tripleMasks.all checkERow10 = true := by
  decide +kernel

private theorem eRow_eq_fast (bl : CellSet) :
    eRow bl = checkERow10 bl.encode := by
  have hnc : ∀ (s : CellSet), noCenter s = (s.encode &&& 48 == 0) := by
    intro s
    have hcm : XFoundation.Fast10.cellsMask [e, f] = 48 := by decide
    have h := XFoundation.Fast10.and_mask_eq_zero s [e, f]
    rw [hcm] at h
    unfold noCenter
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_or] at h
    exact h.symm
  have hkindE : ∀ (b g : CellSet) (tn : Player),
      kindE ⟨b, g, tn⟩ = ((b.encode &&& 48 == 0) && (g.encode &&& 48 == 0)) := by
    intro b g tn; unfold kindE; rw [hnc, hnc]
  have hone : ∀ (b g : CellSet) (tn : Player),
      let own := (Rules.own ⟨b, g, tn⟩).encode
      let opp := (Rules.opponent ⟨b, g, tn⟩).encode
      (b.encode &&& 48 == 0) = true → (g.encode &&& 48 == 0) = true →
      XFoundation.Fast10.live10 b.encode g.encode = true →
      (entryCheck ⟨b, g, tn⟩ && efCheck ⟨b, g, tn⟩) =
        ((XFoundation.Fast10.imm10 own opp || keMask10.testBit (fastIdx10 own opp) ||
          (XFoundation.Fast10.succs10 own opp).any fun p => p.2.2 && blocksMask10.testBit (fastIdx10 p.2.1 p.1)) &&
         (XFoundation.Fast10.imm10 own opp ||
          (XFoundation.Fast10.succs10 own opp).all fun p =>
            !(p.2.2 && ((p.1 ||| p.2.1) &&& 48 == 0) && keMask10.testBit (fastIdx10 p.2.1 p.1)))) := by
    intro b g tn own opp hb0 hg0 hl10
    have hlive : Rules.liveBoard ⟨b, g, tn⟩ = true := by rw [XFoundation.Fast10.liveBoard_eq]; exact hl10
    have hke : kindE ⟨b, g, tn⟩ = true := by rw [hkindE, hb0, hg0]; rfl
    have himm : RMemory.immediate ⟨b, g, tn⟩ = XFoundation.Fast10.imm10 own opp := by
      rw [XFoundation.Fast10.immediate_eq]; cases tn <;> rfl
    unfold entryCheck efCheck
    rw [hke, hlive, himm, ke_contains_eq _ hlive]
    simp only [Bool.and_self, Bool.not_true, Bool.false_or]
    cases hi : XFoundation.Fast10.imm10 own opp with
    | true => simp
    | false =>
      simp only [Bool.false_or]
      let pos : Rules.Position := StrongSolution.posOf ⟨b, g, tn⟩ hlive
      have honL : ∀ (P : Rules.Position → Bool), onLive P ⟨b, g, tn⟩ = P pos := by
        intro P; simp only [onLive, hlive, ↓reduceDIte, pos]
      rw [honL, honL]
      have hl10' : XFoundation.Fast10.live10 own opp = true := (live_own_opp_mem hlive).2.2
      congr 1
      · congr 1
        unfold held
        apply XFoundation.Fast10.any_successors_eq pos hlive
        intro t p hp heq
        have hp22 := succ_live_of_not_imm (CellSet.encode_lt _) (CellSet.encode_lt _) hl10' hi hp
        have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10' pos.val.turn hp
        rw [heq] at hb
        have htlive : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
        obtain ⟨hownT, hoppT⟩ := own_opp_decodeNext hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
        rw [blocks_eq_mask t htlive, hp22, Bool.true_and, hownT, hoppT]
      · apply XFoundation.Fast10.all_successors_eq pos hlive
        intro t p hp heq
        have hp22 := succ_live_of_not_imm (CellSet.encode_lt _) (CellSet.encode_lt _) hl10' hi hp
        have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10' pos.val.turn hp
        rw [heq] at hb
        have htlive : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
        obtain ⟨hownT, hoppT⟩ := own_opp_decodeNext hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
        rw [ke_contains_eq t.val htlive, hp22, Bool.true_and, hownT, hoppT]
        have hkE_t : kindE t.val = ((p.1 ||| p.2.1) &&& 48 == 0) := by
          have hk1 : kindE t.val = ((t.val.black.encode &&& 48 == 0) && (t.val.gray.encode &&& 48 == 0)) := by
            rcases t with ⟨⟨tb, tg, ttn⟩, _⟩; exact hkindE tb tg ttn
          rw [hk1, hb.2.2.2.2.1, hb.2.2.2.2.2, or_and48_eq_zero]
          cases tn
          · rfl
          · exact Bool.and_comm _ _
        rw [hkE_t]
  unfold eRow checkERow10
  cases hb0 : (bl.encode &&& 48 == 0) with
  | false =>
    have hbne : (bl.encode &&& 48 != 0) = true := by unfold bne; simp [hb0]
    simp only [hbne, ↓reduceIte]
    apply List.all_eq_true.mpr
    intro gr _
    simp only [List.all_cons, List.all_nil, entryCheck, efCheck, hkindE, hb0,
      Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self]
  | true =>
    have hbne : (bl.encode &&& 48 != 0) = false := by unfold bne; simp [hb0]
    simp only [hbne, Bool.false_eq_true, ↓reduceIte]
    rw [XFoundation.Fast10.triples_eq_decode, List.all_map]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    have hstep : ∀ gm ∈ XFoundation.Fast10.tripleMasks,
        ([Player.first, Player.second].all fun tn => entryCheck ⟨bl, CellSet.decode gm, tn⟩ && efCheck ⟨bl, CellSet.decode gm, tn⟩) =
        (if gm &&& 48 != 0 || !XFoundation.Fast10.live10 bl.encode gm then true
         else
           let ok (own opp : Nat) (succs : List (Nat × Nat × Bool)) : Bool :=
             let ec := XFoundation.Fast10.imm10 own opp || keMask10.testBit (fastIdx10 own opp) ||
               succs.any fun p => p.2.2 && blocksMask10.testBit (fastIdx10 p.2.1 p.1)
             let ef := XFoundation.Fast10.imm10 own opp ||
               succs.all fun p => !(p.2.2 && ((p.1 ||| p.2.1) &&& 48 == 0) && keMask10.testBit (fastIdx10 p.2.1 p.1))
             ec && ef
           ok bl.encode gm (XFoundation.Fast10.succsFrom (XFoundation.Fast10.moverStepsOf bl.encode) bl.encode gm) &&
           ok gm bl.encode (XFoundation.Fast10.succs10 gm bl.encode)) := by
      intro gm hgm
      have hglt := XFoundation.Fast10.tripleMasks_lt hgm
      have hgenc := XFoundation.Fast10.encode_decode gm hglt
      simp only [List.all_cons, List.all_nil, Bool.and_true, XFoundation.Fast10.succsFrom_eq]
      cases hg0 : (gm &&& 48 == 0) with
      | false =>
        have hgne : (gm &&& 48 != 0) = true := by unfold bne; simp [hg0]
        simp only [hgne, Bool.true_or, ↓reduceIte, entryCheck, efCheck, hkindE, hgenc, hg0,
          Bool.and_false, Bool.false_and, Bool.not_false, Bool.and_self]
      | true =>
        have hgne : (gm &&& 48 != 0) = false := by unfold bne; simp [hg0]
        simp only [hgne, Bool.false_or]
        cases hl10 : XFoundation.Fast10.live10 bl.encode gm with
        | false =>
          have hdl1 : Rules.liveBoard ⟨bl, CellSet.decode gm, .first⟩ = false := by
            rw [XFoundation.Fast10.liveBoard_eq, hgenc, hl10]
          have hdl2 : Rules.liveBoard ⟨bl, CellSet.decode gm, .second⟩ = false := by
            rw [XFoundation.Fast10.liveBoard_eq, hgenc, hl10]
          simp only [Bool.not_false, ↓reduceIte, entryCheck, efCheck, hdl1, hdl2,
            Bool.and_false, Bool.true_or, Bool.and_self]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have h1 := hone bl (CellSet.decode gm) .first hb0 (by rw [hgenc]; exact hg0) (by rw [hgenc]; exact hl10)
          have h2 := hone bl (CellSet.decode gm) .second hb0 (by rw [hgenc]; exact hg0) (by rw [hgenc]; exact hl10)
          rw [own_first, opp_first, hgenc] at h1
          rw [own_second, opp_second, hgenc] at h2
          rw [h1, h2]
    exact ⟨fun hall gm hgm => by rw [← hstep gm hgm]; exact hall gm hgm,
           fun hall gm hgm => by dsimp only [Function.comp_apply]; rw [hstep gm hgm]; exact hall gm hgm⟩

private theorem row_of_fast (cs : List Cell10)
    (hm : (CellSet.ofList cs).encode ∈ XFoundation.Fast10.tripleMasks) :
    eRow (CellSet.ofList cs) = true := by
  rw [eRow_eq_fast]
  exact List.all_eq_true.mp eRow_check_all _ hm

/-! ## The 56 rows -/

theorem row_abc : eRow (CellSet.ofList [a,b,c]) = true := row_of_fast [a,b,c] (by decide)
theorem row_hij : eRow (CellSet.ofList [h,i,j]) = true := row_of_fast [h,i,j] (by decide)
theorem row_abd : eRow (CellSet.ofList [a,b,d]) = true := row_of_fast [a,b,d] (by decide)
theorem row_bcg : eRow (CellSet.ofList [b,c,g]) = true := row_of_fast [b,c,g] (by decide)
theorem row_dhi : eRow (CellSet.ofList [d,h,i]) = true := row_of_fast [d,h,i] (by decide)
theorem row_gij : eRow (CellSet.ofList [g,i,j]) = true := row_of_fast [g,i,j] (by decide)
theorem row_abg : eRow (CellSet.ofList [a,b,g]) = true := row_of_fast [a,b,g] (by decide)
theorem row_bcd : eRow (CellSet.ofList [b,c,d]) = true := row_of_fast [b,c,d] (by decide)
theorem row_dij : eRow (CellSet.ofList [d,i,j]) = true := row_of_fast [d,i,j] (by decide)
theorem row_ghi : eRow (CellSet.ofList [g,h,i]) = true := row_of_fast [g,h,i] (by decide)
theorem row_abh : eRow (CellSet.ofList [a,b,h]) = true := row_of_fast [a,b,h] (by decide)
theorem row_ahi : eRow (CellSet.ofList [a,h,i]) = true := row_of_fast [a,h,i] (by decide)
theorem row_bcj : eRow (CellSet.ofList [b,c,j]) = true := row_of_fast [b,c,j] (by decide)
theorem row_cij : eRow (CellSet.ofList [c,i,j]) = true := row_of_fast [c,i,j] (by decide)
theorem row_abi : eRow (CellSet.ofList [a,b,i]) = true := row_of_fast [a,b,i] (by decide)
theorem row_bci : eRow (CellSet.ofList [b,c,i]) = true := row_of_fast [b,c,i] (by decide)
theorem row_bhi : eRow (CellSet.ofList [b,h,i]) = true := row_of_fast [b,h,i] (by decide)
theorem row_bij : eRow (CellSet.ofList [b,i,j]) = true := row_of_fast [b,i,j] (by decide)
theorem row_abj : eRow (CellSet.ofList [a,b,j]) = true := row_of_fast [a,b,j] (by decide)
theorem row_aij : eRow (CellSet.ofList [a,i,j]) = true := row_of_fast [a,i,j] (by decide)
theorem row_bch : eRow (CellSet.ofList [b,c,h]) = true := row_of_fast [b,c,h] (by decide)
theorem row_chi : eRow (CellSet.ofList [c,h,i]) = true := row_of_fast [c,h,i] (by decide)
theorem row_acd : eRow (CellSet.ofList [a,c,d]) = true := row_of_fast [a,c,d] (by decide)
theorem row_acg : eRow (CellSet.ofList [a,c,g]) = true := row_of_fast [a,c,g] (by decide)
theorem row_dhj : eRow (CellSet.ofList [d,h,j]) = true := row_of_fast [d,h,j] (by decide)
theorem row_ghj : eRow (CellSet.ofList [g,h,j]) = true := row_of_fast [g,h,j] (by decide)
theorem row_ach : eRow (CellSet.ofList [a,c,h]) = true := row_of_fast [a,c,h] (by decide)
theorem row_acj : eRow (CellSet.ofList [a,c,j]) = true := row_of_fast [a,c,j] (by decide)
theorem row_ahj : eRow (CellSet.ofList [a,h,j]) = true := row_of_fast [a,h,j] (by decide)
theorem row_chj : eRow (CellSet.ofList [c,h,j]) = true := row_of_fast [c,h,j] (by decide)
theorem row_aci : eRow (CellSet.ofList [a,c,i]) = true := row_of_fast [a,c,i] (by decide)
theorem row_bhj : eRow (CellSet.ofList [b,h,j]) = true := row_of_fast [b,h,j] (by decide)
theorem row_adg : eRow (CellSet.ofList [a,d,g]) = true := row_of_fast [a,d,g] (by decide)
theorem row_cdg : eRow (CellSet.ofList [c,d,g]) = true := row_of_fast [c,d,g] (by decide)
theorem row_dgh : eRow (CellSet.ofList [d,g,h]) = true := row_of_fast [d,g,h] (by decide)
theorem row_dgj : eRow (CellSet.ofList [d,g,j]) = true := row_of_fast [d,g,j] (by decide)
theorem row_adh : eRow (CellSet.ofList [a,d,h]) = true := row_of_fast [a,d,h] (by decide)
theorem row_cgj : eRow (CellSet.ofList [c,g,j]) = true := row_of_fast [c,g,j] (by decide)
theorem row_adi : eRow (CellSet.ofList [a,d,i]) = true := row_of_fast [a,d,i] (by decide)
theorem row_bdh : eRow (CellSet.ofList [b,d,h]) = true := row_of_fast [b,d,h] (by decide)
theorem row_bgj : eRow (CellSet.ofList [b,g,j]) = true := row_of_fast [b,g,j] (by decide)
theorem row_cgi : eRow (CellSet.ofList [c,g,i]) = true := row_of_fast [c,g,i] (by decide)
theorem row_adj : eRow (CellSet.ofList [a,d,j]) = true := row_of_fast [a,d,j] (by decide)
theorem row_agj : eRow (CellSet.ofList [a,g,j]) = true := row_of_fast [a,g,j] (by decide)
theorem row_cdh : eRow (CellSet.ofList [c,d,h]) = true := row_of_fast [c,d,h] (by decide)
theorem row_cgh : eRow (CellSet.ofList [c,g,h]) = true := row_of_fast [c,g,h] (by decide)
theorem row_agh : eRow (CellSet.ofList [a,g,h]) = true := row_of_fast [a,g,h] (by decide)
theorem row_cdj : eRow (CellSet.ofList [c,d,j]) = true := row_of_fast [c,d,j] (by decide)
theorem row_agi : eRow (CellSet.ofList [a,g,i]) = true := row_of_fast [a,g,i] (by decide)
theorem row_bdj : eRow (CellSet.ofList [b,d,j]) = true := row_of_fast [b,d,j] (by decide)
theorem row_bgh : eRow (CellSet.ofList [b,g,h]) = true := row_of_fast [b,g,h] (by decide)
theorem row_cdi : eRow (CellSet.ofList [c,d,i]) = true := row_of_fast [c,d,i] (by decide)
theorem row_bdg : eRow (CellSet.ofList [b,d,g]) = true := row_of_fast [b,d,g] (by decide)
theorem row_dgi : eRow (CellSet.ofList [d,g,i]) = true := row_of_fast [d,g,i] (by decide)
theorem row_bdi : eRow (CellSet.ofList [b,d,i]) = true := row_of_fast [b,d,i] (by decide)
theorem row_bgi : eRow (CellSet.ofList [b,g,i]) = true := row_of_fast [b,g,i] (by decide)

/-! ## Every E board -/

set_option maxRecDepth 100000 in
/-- A black triple without a center is one of the 56. -/
theorem outer_cover : XFoundation.triples.all (fun bl => !noCenter bl || outerTriples.contains bl) = true := by
  decide +kernel

theorem all_rows : outerTriples.all eRow = true := by
  simp only [outerTriples, List.all_cons, List.all_nil, row_abc, row_hij, row_abd, row_bcg, row_dhi, row_gij, row_abg, row_bcd, row_dij, row_ghi, row_abh, row_ahi, row_bcj, row_cij, row_abi, row_bci, row_bhi, row_bij, row_abj, row_aij, row_bch, row_chi, row_acd, row_acg, row_dhj, row_ghj, row_ach, row_acj, row_ahj, row_chj, row_aci, row_bhj, row_adg, row_cdg, row_dgh, row_dgj, row_adh, row_cgj, row_adi, row_bdh, row_bgj, row_cgi, row_adj, row_agj, row_cdh, row_cgh, row_agh, row_cdj, row_agi, row_bdj, row_bgh, row_cdi, row_bdg, row_dgi, row_bdi, row_bgi, Bool.and_self]

theorem at_board (s : Rules.Position) (live : Rules.winner s = none) (kind : kindE s.val = true) :
    entryCheck s.val = true ∧ efCheck s.val = true := by
  have board := Rules.live_of_no_winner s live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at board
  have black := XFoundation.triple_cover s.val.black board.1.2
  have gray := XFoundation.triple_cover s.val.gray board.2
  have none : noCenter s.val.black = true := by
    simp only [kindE, Bool.and_eq_true] at kind
    exact kind.1
  have outer := List.all_eq_true.mp outer_cover _ black
  simp only [none, Bool.not_true, Bool.false_or] at outer
  have row := List.all_eq_true.mp all_rows _ (List.contains_iff_mem.mp outer)
  simp only [eRow] at row
  have cell := List.all_eq_true.mp row _ gray
  rcases s with ⟨⟨bl, gr, tn⟩, _⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at cell
  cases tn
  · exact cell.1
  · exact cell.2

/-! ## Not in `L` -/

theorem no_two_of_none {x : CellSet} (h : noCenter x = true) : RMemory.bothCenters x = false := by
  simp only [noCenter, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [RMemory.bothCenters, h.1]

/-- In E the side that just moved holds no center, so `lle 0` fails. -/
theorem not_lle0 {t : Rules.Position} (kind : kindE t.val = true) : lle 0 t = false := by
  have other : noCenter (RMemory.other t.val) = true := by
    rcases hs : t.val with ⟨_, _, tn⟩
    rw [hs] at kind
    simp only [kindE, Bool.and_eq_true] at kind
    cases tn
    · exact kind.2
    · exact kind.1
  simp [lle, owns_other, no_two_of_none other]

/-- Outside an immediate exit and K_E, an E position is not in `L`. -/
theorem e_not_L (t : Rules.Position) (live : Rules.winner t = none) (kind : kindE t.val = true)
    (imm : RMemory.immediate t.val = false) (notK : (orbits kE).contains t.val = false) : L t = false := by
  have row := (at_board t live kind).1
  simp only [entryCheck, Rules.live_of_no_winner t live, kind, imm, notK, Bool.and_self, Bool.not_true,
    Bool.or_false, Bool.false_or] at row
  obtain ⟨u, mem, blk⟩ := List.any_eq_true.mp (onLive_at t live row)
  simp only [blocks, Bool.and_eq_true, Bool.not_eq_true'] at blk
  cases l : L t with
  | false => rfl
  | true =>
    exfalso
    rcases lle_cases 6 (by omega) l with zero | every
    · rw [not_lle0 kind] at zero
      cases zero
    · have w := every u mem
      rw [not_W blk.1 (List.all_eq_true.mp blk.2)] at w
      cases w

/-- An E position of `L` is a copy of K_E. -/
theorem e_L_in_K (t : Rules.Position) (l : L t = true) (kind : kindE t.val = true) :
    (orbits kE).contains t.val = true := by
  have live := lle_live l
  cases imm : RMemory.immediate t.val with
  | true =>
    exfalso
    have w : W t = true := wle_up (c0_level live (by simp [c0, imm])) (by omega)
    rw [W_L_disjoint t w] at l
    cases l
  | false =>
    cases k : (orbits kE).contains t.val with
    | true => rfl
    | false =>
      rw [e_not_L t live kind imm k] at l
      cases l

/-! ## E-DIRECT section 4 -/

/-- A move inside E into `L` needs an immediate exit at the start. -/
theorem e_internal (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindE s.val = true)
    (mem : t ∈ Rules.successors s) (inside : kindE t.val = true) (lost : L t = true) :
    RMemory.immediate s.val = true := by
  have inK := e_L_in_K t lost inside
  cases imm : RMemory.immediate s.val with
  | true => rfl
  | false =>
    exfalso
    have row := (at_board s live kind).2
    simp only [efCheck, Rules.live_of_no_winner s live, kind, imm, Bool.and_self, Bool.not_true,
      Bool.false_or] at row
    have := List.all_eq_true.mp (onLive_at s live row) t mem
    rw [inside, inK] at this
    simp at this

/-- An E position of `W` has an immediate exit or a move out of E into `L`. -/
theorem e_exit (s : Rules.Position) (w : W s = true) (kind : kindE s.val = true) :
    RMemory.immediate s.val = true ∨ ∃ t ∈ Rules.successors s, kindE t.val = false ∧ L t = true := by
  have live := wle_live w
  rcases wle_cases 5 (by omega) w with zero | ⟨t, mem, lost⟩
  · left
    simp only [wle, owns_turn, Bool.and_eq_true] at zero
    have own : noCenter (RMemory.own s.val) = true := own_none_of_kindE _ kind
    have c : c0 s.val = true := zero.2
    simpa [c0, no_two_of_none own] using c
  · cases k : kindE t.val with
    | false => exact Or.inr ⟨t, mem, k, lost⟩
    | true => exact Or.inl (e_internal s t live kind mem k lost)

end Abalone.StructuralEDirect

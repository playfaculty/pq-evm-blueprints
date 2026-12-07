// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.37;
import "../contracts/LeanPcs8288Verifier.sol";
interface Vm {
 struct Rec { bytes32[] topics; bytes data; address emitter; }
 function recordLogs() external;
 function getRecordedLogs() external returns (Rec[] memory);
 function readFile(string calldata) external view returns(string memory);
 function parseJsonBytes(string calldata,string calldata) external pure returns(bytes memory);
 function parseJsonBytes32(string calldata,string calldata) external pure returns(bytes32);
 function parseJsonUint(string calldata,string calldata) external pure returns(uint256);
 function parseJsonString(string calldata,string calldata) external pure returns(string memory);
 function toString(uint256) external pure returns(string memory);
 function toString(bool) external pure returns(string memory);
 function toString(bytes calldata) external pure returns(string memory);
 function lastCallGas() external view returns(uint64 gasLimit,uint64 gasTotalUsed,uint64 gasMemoryUsed,int64 gasRefunded,uint64 gasRemaining);
}
contract V7Gas {
 Vm constant vm=Vm(address(uint160(uint256(keccak256('hevm cheat code')))));
 event log(string);
 function input(string memory j,string memory p) internal pure returns(bytes32 h,uint32 n,bytes memory proof) {
  h=vm.parseJsonBytes32(j,string.concat(p,'.depsHash')); n=uint32(vm.parseJsonUint(j,string.concat(p,'.claimCount'))); proof=vm.parseJsonBytes(j,string.concat(p,'.whirProofHex'));
 }
 function testVectors() public {
  string memory j=vm.readFile('artifacts/vectors.json'); LeanPcs8288Verifier v=new LeanPcs8288Verifier();
  string[10] memory ps=[string('mca128'),'mca128','mca128','mca128','mca128','johnson128','johnson128','johnson128','johnson128','johnson128'];
  string[10] memory ks=[string('1'),'32','64','128','256','1','32','64','128','256'];
  for(uint i;i<10;i++) { (bytes32 h,uint32 n,bytes memory proof)=input(j,string.concat('.',ps[i],'[\"',ks[i],'\"]'));
   bytes memory data=abi.encodeCall(v.verify8288BatchProfile,(h,n,uint8(i<5?1:2),proof)); vm.recordLogs(); uint beforeGas=gasleft(); (bool ok,bytes memory ret)=address(v).call(data); uint delta=beforeGas-gasleft(); (,uint64 used,,,)=vm.lastCallGas(); bool value=ok&&ret.length==32&&abi.decode(ret,(bool));
   emit log(string.concat('MEASURE mainline ',ps[i],' ',ks[i],' bytes=',vm.toString(data.length),' exec=',vm.toString(used),' calldata=',vm.toString(data.length*16),' sum=',vm.toString(uint(used)+data.length*16),' delta=',vm.toString(delta),' success=',vm.toString(ok),' value=',vm.toString(value),' return=',vm.toString(ret))); require(value,'vector rejected'); Vm.Rec[] memory logs=vm.getRecordedLogs(); for(uint nn;nn<logs.length;nn++){Vm.Rec memory z=logs[nn];if(z.topics.length==3&&uint(z.topics[0])==0xda5f){emit log(string.concat('IDS ',ps[i],' ',ks[i],' ',vm.toString(uint(z.topics[1])),' ',vm.toString(uint(z.topics[2])),' ',vm.toString(z.data)));}}
  }
 }

}
